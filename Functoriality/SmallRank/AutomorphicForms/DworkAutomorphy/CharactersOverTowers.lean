import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.ImageOfTwist
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.NumberFields.BiquadraticExtensions.QuadraticRoot
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TameCharacters
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.MonomialRepresentation
import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.Transfer
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

noncomputable section
namespace DworkFamily.CharacterTwistImage
open PolarisedDeformation
variable {l n : ℕ} [Fact l.Prime]

def teichmullerUnitLift (l : ℕ) [Fact l.Prime] : (kl l)ˣ →* (Ol l)ˣ := (TensorProductLifting.teich l).choose
lemma residueUnit_teichmullerUnitLift (x : (kl l)ˣ) : residueUnit₃ l (teichmullerUnitLift l x) = x := Units.ext ((TensorProductLifting.teich l).choose_spec x)

lemma hom_inv {Q : Type} [Group Q] {H : Subgroup G} {θ : G → Q} (h : IsHom H θ) {g : G} (hg : g ∈ H) :
    θ g⁻¹ = (θ g)⁻¹ := by
  have e1 : θ 1 = 1 := by
    have := h 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have := h g hg g⁻¹ (H.inv_mem hg)
  rw [mul_inv_cancel, e1] at this
  exact eq_inv_of_mul_eq_one_right this.symm

lemma isConjDualFiniteOrderChar_mono {A : Type} [CommRing A] {L K : Fld} (hL : Fd L) (hK : Fd K) (le : L ≤ K) {η : G → Aˣ} (h : IsConjDualFiniteOrderChar L η) :
    IsConjDualFiniteOrderChar K η := by
  obtain ⟨N, fN, hN⟩ := h.sm
  exact ⟨fun a ha b hb => h.hom a (Gal_anti le ha) b (Gal_anti le hb), ⟨N, fN, fun g hg => hN g (Gal_anti le hg)⟩,
    fun s hs sn g hg => h.cd s (Gal_anti (mh1.maximalReal_mono le) hs) (fun m => sn (BrauerDescentCMFields.cm_key hL hK le ⟨hs, m⟩)) g (Gal_anti le hg)⟩

lemma cd_teichmullerUnitLift {K : Fld} {η : G → (kl l)ˣ} (h : IsConjDualFiniteOrderChar K η) : IsConjDualFiniteOrderChar K fun g => teichmullerUnitLift l (η g) := by
  obtain ⟨N, fN, hN⟩ := h.sm
  refine ⟨fun a ha b hb => by simp only [h.hom a ha b hb, map_mul], ⟨N, fN, fun g hg m => by
    simp only [hN g hg m, map_one]⟩, fun s hs sn g hg => ?_⟩
  rw [← map_mul, h.cd s hs sn g hg, map_one]

lemma pol_tw {K : Fld} {R : Rep n (Ol l)} {θ : G → (Ol l)ˣ} (h : IsConjDualFiniteOrderChar K θ) (hp : Pol (kp K) K (eps l) (gen R)) :
    Pol (kp K) K (eps l) (gen (TensorProductLifting.tw R θ)) := by
  intro s hs sn g hg
  have e2 : θ (s * g * s⁻¹) = θ g⁻¹ := by
    rw [hom_inv h.hom hg]
    exact eq_inv_of_mul_eq_one_left (h.cd s hs sn g hg)
  rw [AutomorphicRepresentationsGL.gen_tw, AutomorphicRepresentationsGL.gen_tw, Matrix.trace_smul, Matrix.trace_smul, e2, ← hp s hs sn g hg]
  simp only [smul_eq_mul]
  ring

lemma tw_one {A : Type} [CommRing A] {θ : G → Aˣ} {g : G} (h : θ g = 1) (R : Rep n A) : TensorProductLifting.tw R θ g = R g :=
  Units.ext (by rw [tw_val, h]; simp)

lemma gen_tw_one {θ : G → (Ol l)ˣ} {g : G} (h : θ g = 1) (R : Rep n (Ol l)) : gen (TensorProductLifting.tw R θ) g = gen R g := by
  show Matrix.GeneralLinearGroup.map _ (TensorProductLifting.tw R θ g) = Matrix.GeneralLinearGroup.map _ (R g)
  rw [tw_one h]

lemma galoisType_twist_of_split_extension {L K : Fld} [NumberField L] [NumberField K] {ι : Ql l ≃+* ℂ} {P : Ideal Zb} {R : Rep n (Ol l)}
    {θ : G → (Ol l)ˣ} {e : ℕ} (le : L ≤ K) (s : loc L P ≤ Gal K) (u : ∀ g ∈ Ine P ⊓ Gal K, θ g = 1)
    (h : TyG ι L P R e) : TyG ι K P (TensorProductLifting.tw R θ) e := by
  obtain ⟨pe, J, el, mx, nl, ϑ, t, cp, od, χ, Y, hχ, hd⟩ := h
  have q := mh1.residueCard_eq_of_split₂ le mx s
  have ei : (Ine P ⊓ Gal L : Subgroup G) = Ine P ⊓ Gal K := le_antisymm
    (fun g hg => ⟨hg.1, s ⟨Ine_le_Dec P hg.1, hg.2⟩⟩) (fun g hg => ⟨hg.1, Gal_anti le hg.2⟩)
  refine ⟨pe, J, el, mx, nl, ϑ, ?_, q ▸ cp, q ▸ od, χ, Y, q ▸ hχ, fun g hg => ?_⟩
  · unfold Tm at t ⊢
    rwa [← ei]
  · rw [gen_tw_one (u g hg)]
    exact hd g (ei ▸ hg)

lemma divisionPlaces_of_le {D : Set (Ideal Zb)} {L K : Fld} (hL : Fd L) (hK : Fd K) (le : L ≤ K) (d : IsSplitPlaceSetAwayFromEll l L D) : IsSplitPlaceSetAwayFromEll l K D :=
  ⟨d.max, fun P hP => mh1.spl_mono hL.1 hK.1 le (d.spl P hP), d.ne, d.fin,
    fun P hP g hg => d.inv P hP g (Gal_anti (mh1.maximalReal_mono le) hg)⟩

lemma prime_mem {P : Ideal Zb} (hP : P.IsMaximal) (a : ℕ) :
    0 < a → (a : Zb) ∈ P → ∃ q, q.Prime ∧ q ∣ a ∧ (q : Zb) ∈ P := by
  induction a using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro _ h; exact absurd ((Ideal.eq_top_iff_one P).2 (by simpa using h)) hP.ne_top
  | prime q hq => intro _ h; exact ⟨q, hq, dvd_rfl, h⟩
  | mul a b iha ihb =>
    intro h m
    rw [Nat.cast_mul] at m
    rcases hP.isPrime.mem_or_mem m with m | m
    · obtain ⟨q, a1, a2, a3⟩ := iha (by
        rcases Nat.eq_zero_or_pos a with e | e
        · subst e; simp at h
        · exact e) m
      exact ⟨q, a1, a2.mul_right b, a3⟩
    · obtain ⟨q, a1, a2, a3⟩ := ihb (by
        rcases Nat.eq_zero_or_pos b with e | e
        · subst e; simp at h
        · exact e) m
      exact ⟨q, a1, a2.mul_left a, a3⟩

lemma ram_B {N : Fld} (fN : FiniteDimensional ℚ N) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ≤ Gal N := by
  haveI : NumberField N := { to_charZero := inferInstance, to_finiteDimensional := fN }
  obtain ⟨A, A0, hA⟩ := TotallyRealFunctoriality.V4.exists_A N
  refine ⟨A.primeFactors, fun P hP o => hA P hP fun m => ?_⟩
  obtain ⟨q, a1, a2, a3⟩ := prime_mem hP A A0 m
  exact o q (Nat.mem_primeFactors.2 ⟨a1, a2, A0.ne'⟩) a1 a3

lemma prime_le_residueCard₂ {K : Fld} [NumberField K] {P : Ideal Zb} {p : ℕ} (pp : p.Prime) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    p ≤ GaloisComparison.qq K P := by
  haveI : P.IsMaximal := hP
  have hq : 1 < GaloisComparison.qq K P := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  show p ≤ Nat.card (𝓞 K ⧸ P.under (𝓞 K))
  have hq' : 1 < Nat.card (𝓞 K ⧸ P.under (𝓞 K)) := hq
  haveI : (P.under (𝓞 K)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  letI := Ideal.Quotient.field (P.under (𝓞 K))
  have hf : Finite (𝓞 K ⧸ P.under (𝓞 K)) := Nat.finite_of_card_ne_zero (by omega)
  haveI := Fintype.ofFinite (𝓞 K ⧸ P.under (𝓞 K))
  haveI : Fact p.Prime := ⟨pp⟩
  haveI : CharP (𝓞 K ⧸ P.under (𝓞 K)) p := (CharP.charP_iff_prime_eq_zero pp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (P.under (𝓞 K))), Ideal.Quotient.eq_zero_iff_mem]
    simpa [Ideal.under, Ideal.mem_comap] using hp)
  obtain ⟨m, -, e⟩ := FiniteField.card (𝓞 K ⧸ P.under (𝓞 K)) p
  rw [Nat.card_eq_fintype_card, e]
  exact Nat.le_self_pow m.pos.ne' p

end DworkFamily.CharacterTwistImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

noncomputable section
namespace DworkFamily
namespace CharacterTwistImage
open PolarisedDeformation
variable {l n : ℕ} [Fact l.Prime]

lemma tw_inv {A : Type} [CommRing A] (r : Rep n A) (θ : G → Aˣ) : TensorProductLifting.tw (TensorProductLifting.tw r θ) (fun g => (θ g)⁻¹) = r := by
  rw [tw_tw]
  funext g
  exact tw_one (mul_inv_cancel _) r

end CharacterTwistImage

end DworkFamily

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
variable {l n : ℕ} [Fact l.Prime]

lemma exists_finset_notMem_maximal_of_ne_zero {y : Zb} (hy : y ≠ 0) : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → y ∉ P := by
  have h := Ideal.comap_ne_bot_of_integral_mem (R := ℤ) (I := Ideal.span {y}) hy (Ideal.subset_span rfl)
    (Algebra.IsIntegral.isIntegral y)
  obtain ⟨m, hm, m0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hm' : ((m.natAbs : ℕ) : Zb) ∈ Ideal.span {y} := by
    have : (algebraMap ℤ Zb m) ∈ Ideal.span {y} := hm
    rcases Int.natAbs_eq m with e | e
    · rw [e] at this; simpa using this
    · rw [e] at this; simpa using this
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hm'
  refine ⟨m.natAbs.primeFactors, fun P hP o hyP => ?_⟩
  have : ((m.natAbs : ℕ) : Zb) ∈ P := hz ▸ P.mul_mem_left z hyP
  obtain ⟨q, a1, a2, a3⟩ := CharacterTwistImage.prime_mem hP m.natAbs (Int.natAbs_pos.2 m0) this
  exact o q (Nat.mem_primeFactors.2 ⟨a1, a2, (Int.natAbs_pos.2 m0).ne'⟩) a1 a3

lemma den_ex (lp : l.Prime) {x : Qb} (h : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IntAt P x) :
    ∃ (m : ℕ) (y : Zb), 0 < m ∧ ¬ l ∣ m ∧ (y : Qb) = m * x := by
  let I : Ideal Zb :=
    { carrier := {s | ∃ y : Zb, algebraMap Zb Qb y = algebraMap Zb Qb s * x}
      add_mem' := by
        rintro a b ⟨y, hy⟩ ⟨z, hz⟩
        exact ⟨y + z, by rw [map_add, map_add, hy, hz]; ring⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨y, hy⟩
        exact ⟨c * y, by simp only [smul_eq_mul]; rw [map_mul, map_mul, hy]; ring⟩ }
  have key : ∃ m : ℤ, m ∈ I.comap (algebraMap ℤ Zb) ∧ ¬ (l : ℤ) ∣ m := by
    by_contra hc
    push Not at hc
    have le : I.comap (algebraMap ℤ Zb) ≤ Ideal.span {(l : ℤ)} := fun m hm =>
      Ideal.mem_span_singleton.2 (hc m hm)
    have pr : (Ideal.span {(l : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast lp.ne_zero)).2 (Nat.prime_iff_prime_int.1 lp)
    obtain ⟨Q, hQ, qp, qc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {(l : ℤ)}) I le
    have lQ : (l : Zb) ∈ Q := by
      have : (l : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := qc ▸ Ideal.subset_span rfl
      simpa using this
    have mx : (Ideal.span {(l : ℤ)}).IsMaximal := pr.isMaximal (by
      simpa using (by exact_mod_cast lp.ne_zero : (l : ℤ) ≠ 0))
    have qm : Q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q (qc ▸ mx)
    obtain ⟨a, b, bQ, e⟩ := h Q qm lQ
    exact bQ (hQ ⟨a, by rw [mul_comm]; exact e.symm⟩)
  obtain ⟨m, ⟨y, hy⟩, hl⟩ := key
  have m0 : m ≠ 0 := fun e => hl (e ▸ dvd_zero _)
  refine ⟨m.natAbs, if 0 ≤ m then y else -y, Int.natAbs_pos.2 m0, fun d => hl (Int.natCast_dvd.2 d), ?_⟩
  have hy' : algebraMap Zb Qb y = (m : Qb) * x := by simpa using hy
  show algebraMap Zb Qb _ = _
  by_cases s : 0 ≤ m
  · rw [if_pos s, hy']
    have : ((m.natAbs : ℕ) : Qb) = (m : Qb) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg s]
    rw [this]
  · rw [if_neg s, map_neg, hy']
    have : ((m.natAbs : ℕ) : Qb) = -(m : Qb) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (by omega)]; simp
    rw [this]; ring

lemma not_mem_of_unit {P : Ideal Zb} {y : Zb} (h : UnitAt P (y : Qb)) : y ∉ P := fun m => by
  obtain ⟨y0, -, a, b, bP, e⟩ := h
  have e' : algebraMap Zb Qb y ≠ 0 := y0
  have e2 : (algebraMap Zb Qb y)⁻¹ * algebraMap Zb Qb b = algebraMap Zb Qb a := e
  have : b = y * a := by
    apply RingOfIntegers.coe_injective (K := Qb)
    show algebraMap Zb Qb b = algebraMap Zb Qb (y * a)
    rw [map_mul, ← e2]
    field_simp
  exact bP (this ▸ P.mul_mem_right a m)

theorem scale_ex (lp : l.Prime) (N : ℕ) (N0 : 0 < N) {c τ : Qb}
    (hc : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IntAt P c)
    (hτ : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IntAt P τ) :
    ∃ (m : ℕ) (c₁ τ₁ : Zb), 0 < m ∧ ¬ l ∣ m ∧ (c₁ : Qb) = c * (m : Qb) ^ N ∧ (τ₁ : Qb) = τ * m := by
  obtain ⟨a, y, a0, al, ey⟩ := den_ex lp hc
  obtain ⟨b, z, b0, bl, ez⟩ := den_ex lp hτ
  refine ⟨a * b, y * (b : Zb) * ((a * b : ℕ) : Zb) ^ (N - 1), z * a, by positivity,
    fun d => (lp.dvd_mul.1 d).elim al bl, ?_, ?_⟩
  · show algebraMap Zb Qb _ = _
    have ey' : algebraMap Zb Qb y = a * c := ey
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [map_mul, map_pow, map_natCast, ey', Nat.add_sub_cancel]
    push_cast
    ring
  · show algebraMap Zb Qb _ = _
    have ez' : algebraMap Zb Qb z = b * τ := ez
    simp only [map_mul, map_natCast, ez']
    push_cast
    ring

theorem good_off (N : ℕ) {c₁ τ₁ : Zb} (h0 : c₁ ≠ 0) (h1 : τ₁ ^ N - c₁ ≠ 0) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → c₁ ∉ P ∧ τ₁ ^ N - c₁ ∉ P := by
  obtain ⟨B₀, h₀⟩ := exists_finset_notMem_maximal_of_ne_zero h0
  obtain ⟨B₁, h₁⟩ := exists_finset_notMem_maximal_of_ne_zero h1
  exact ⟨B₀ ∪ B₁, fun P hP o => ⟨h₀ P hP fun p hp => o p (Finset.mem_union_left _ hp),
    h₁ P hP fun p hp => o p (Finset.mem_union_right _ hp)⟩⟩

lemma good_mk {N : ℕ} {P : Ideal Zb} {c₁ τ₁ : Zb} (h0 : c₁ ∉ P) (h1 : τ₁ ^ N - c₁ ∉ P) :
    Good N P (c₁ : Qb) (τ₁ : Qb) (Ideal.Quotient.mk P c₁) (Ideal.Quotient.mk P τ₁) :=
  ⟨c₁, τ₁, rfl, rfl, h0, h1, rfl, rfl⟩

lemma pred_cast {A : Type} [CommRing A] {m : ℕ} (e : m = n) (f : ∀ a : ℕ, Rep a A → Prop) {ρ : Rep m A} {ρ' : Rep n A}
    (h : ∀ g i j, (ρ g).val i j = (ρ' g).val (Fin.cast e i) (Fin.cast e j)) (hp : f m ρ) : f n ρ' := by
  subst e
  have : ρ = ρ' := by
    funext g
    exact Units.ext (Matrix.ext fun i j => h g i j)
  exact this ▸ hp

lemma tensor_char_entry_eq_twist {A : Type} [CommRing A] (R : Rep n A) (θ : G → Aˣ) (g : G) (i j : Fin (n * 1)) :
    (tn R (c1 θ) g).val i j =
      (TensorProductLifting.tw R θ g).val (Fin.cast (Nat.mul_one n) i) (Fin.cast (Nat.mul_one n) j) := by
  have key : ∀ i : Fin (n * 1), finProdFinEquiv.symm i = (Fin.cast (Nat.mul_one n) i, (0 : Fin 1)) := fun i => by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp [finProdFinEquiv])
  rw [CharacterTwistImage.tw_val, mt1.tensor_val_eq_reindex_kronecker]
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, key]
  simp [Matrix.kroneckerMap_apply, TensorProductLifting.dg, mul_comm]

variable {k : Fld} {P : Ideal Zb}

lemma cris_tw (hS : PolarisedDeformation.K.Sim) {R : Rep n (Ol l)} {θ : G → (Ol l)ˣ} (t : LocalLiftingRing.At l k P) (i1 : IsRep (loc k P) R)
    (i2 : IsRep (loc k P) (c1 θ)) (c₁ : PadicHodge.D.cris n l k P R) (c₂ : PadicHodge.D.cris 1 l k P (c1 θ)) :
    PadicHodge.D.cris n l k P (TensorProductLifting.tw R θ) :=
  pred_cast (Nat.mul_one n) (fun a ρ => PadicHodge.D.cris a l k P ρ) (tensor_char_entry_eq_twist R θ)
    ((hS l n 1 k P R (c1 θ) t i1 i2).1 c₁ c₂)

lemma deRham_twist_weights_sum (hS : PolarisedDeformation.K.Sim) {R : Rep n (Ol l)} {θ : G → (Ol l)ˣ} {h h' : HodgeTateWeightFamily l} (t : LocalLiftingRing.At l k P)
    (i1 : IsRep (loc k P) R) (i2 : IsRep (loc k P) (c1 θ)) (d₁ : PadicHodge.D.dR n l k P R h)
    (d₂ : PadicHodge.D.dR 1 l k P (c1 θ) h') : PadicHodge.D.dR n l k P (TensorProductLifting.tw R θ) fun j => multisetSumset (h j) (h' j) :=
  pred_cast (Nat.mul_one n) (fun a ρ => PadicHodge.D.dR a l k P ρ fun j => multisetSumset (h j) (h' j)) (tensor_char_entry_eq_twist R θ)
    ((hS l n 1 k P R (c1 θ) t i1 i2).2.1 _ _ d₁ d₂)

lemma cris_inv (hS : PolarisedDeformation.K.Sim) {θ : G → (Ol l)ˣ} (t : LocalLiftingRing.At l k P) (i1 : IsRep (loc k P) (c1 θ))
    (i2 : IsRep (loc k P) (c1 fun g => (θ g)⁻¹)) (c₁ : PadicHodge.D.cris 1 l k P (c1 θ)) :
    PadicHodge.D.cris 1 l k P (c1 fun g => (θ g)⁻¹) := by
  have s := hS l 1 1 k P (c1 fun g => (θ g)⁻¹) (c1 θ) t i2 i1
  have one := (s.2.2.2.2.2.1 0 (fun _ => 1) (fun g => by simp)).2.1
  have tr : PadicHodge.D.cris (1 * 1) l k P (tn (c1 fun g => (θ g)⁻¹) (c1 θ)) :=
    pred_cast (Nat.mul_one 1).symm (fun a ρ => PadicHodge.D.cris a l k P ρ) (fun g i j => by
      rw [show (tn (c1 fun g => (θ g)⁻¹) (c1 θ) g).val _ _ = _ from tensor_char_entry_eq_twist _ θ g _ _, CharacterTwistImage.tw_val]
      have : i = j := Subsingleton.elim _ _
      subst this
      simp [TensorProductLifting.dg]) one
  exact (s.2.2.1 tr).1 one_pos c₁

theorem box_tw (hS : PolarisedDeformation.K.Sim) (hLw : LocalLiftingRing.Laws PadicHodge.D) {R R₀ : Rep n (Ol l)} {θ : G → (Ol l)ˣ} {h : HodgeTateWeightFamily l}
    (t : LocalLiftingRing.At l k P) (i1 : IsRep (loc k P) R) (i0 : IsRep (loc k P) R₀) (i2 : IsRep (loc k P) (c1 θ))
    (c₁ : PadicHodge.D.cris n l k P R) (c₂ : PadicHodge.D.cris 1 l k P (c1 θ)) (d₁ : PadicHodge.D.dR n l k P R h)
    (d₀ : PadicHodge.D.dR n l k P R₀ h) (dη : PadicHodge.D.dR n l k P (TensorProductLifting.tw R₀ θ) (eta l n))
    (iw : IsRep (loc k P) (TensorProductLifting.tw R θ)) (iw0 : IsRep (loc k P) (TensorProductLifting.tw R₀ θ)) :
    TameTaylorWilesSystems.Box n (n - 1) k P (TensorProductLifting.tw R θ) := by
  obtain ⟨h', d₂⟩ := hLw.ex 1 l k P (c1 θ) t i2 c₂
  have e0 := deRham_twist_weights_sum hS t i0 i2 d₀ d₂
  have e1 := deRham_twist_weights_sum hS t i1 i2 d₁ d₂
  have u := (hLw.uniq n l k P (TensorProductLifting.tw R₀ θ) _ _ t iw0 e0).1 dη
  have d := (hLw.uniq n l k P (TensorProductLifting.tw R θ) _ (eta l n) t iw e1).2 u
  refine ⟨cris_tw hS t i1 i2 c₁ c₂, eta l n, d, fun j _ a ha => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
  have := i.2
  constructor <;> omega

end ClearedFamilyPolarisation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {l n : ℕ} [Fact l.Prime]

lemma nil_conj {R : Rep n (Ol l)} {K : Fld} (r : IsRep (Gal K) R) {g y : G} (hg : g ∈ Gal K) (hy : y ∈ Gal K)
    (h : IsNilpotent ((gen R y).val - 1)) : IsNilpotent ((gen R (g * y * g⁻¹)).val - 1) := by
  have e : gen R (g * y * g⁻¹) = gen R g * gen R y * (gen R g)⁻¹ := by
    have h1 := r.1 (g * y) (mul_mem hg hy) g⁻¹ (inv_mem hg)
    have h2 := r.1 g hg y hy
    have h3 : R g⁻¹ = (R g)⁻¹ := CharacterTwistImage.hom_inv r.1 hg
    simp only [gen, h1, h2, h3, map_mul, map_inv]
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  set u : (Matrix (Fin n) (Fin n) (Ql l))ˣ := gen R g
  have e2 : (gen R (g * y * g⁻¹)).val - 1 = (u : Matrix (Fin n) (Fin n) (Ql l)) * ((gen R y).val - 1) * (u⁻¹ : _ˣ) := by
    rw [e]
    simp [mul_sub, sub_mul, u]
  rw [e2, Units.conj_pow, hk]
  simp

theorem exists_field_inertia_unipotent_uniform (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) {K : Fld} (fK : FiniteDimensional ℚ K) {R : Rep n (Ol l)}
    (r : IsRep (Gal K) R) {Z : Set (Ideal Zb)} {B : Finset ℕ}
    (hZ : ∀ P ∈ Z, P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ ∀ P ∈ Z, ∀ x ∈ Ine P ⊓ Gal K ⊓ Gal N,
      IsNilpotent ((gen R x).val - 1) := by
  obtain ⟨T, -, tT, cT⟩ := mh1.reps_of hFl fK (S := Z) (B := B) fun P h => ⟨(hZ P h).1, (hZ P h).2.1⟩
  have ex : ∀ T' : Finset (Ideal Zb), (∀ Q ∈ T', Q ∈ Z) → ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧
      ∀ Q ∈ T', ∀ x ∈ Ine Q ⊓ Gal K ⊓ Gal N, IsNilpotent ((gen R x).val - 1) := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨⊥, inferInstance, ⟨bot_le, fun g _ h _ => Gal_bot _⟩, fun Q h => by simp at h⟩
    | insert Q T' _ ih =>
      intro hq
      obtain ⟨N₂, f2, g2, k2⟩ := ih fun P h => hq P (Finset.mem_insert_of_mem h)
      have hQ := hZ Q (hq Q (Finset.mem_insert_self _ _))
      obtain ⟨N₁, f1, g1, k1⟩ := hQU l n K Q R fK hQ.1 hQ.2.2 (r.mono loc_le)
      refine ⟨N₁ ⊔ N₂, fd_sup f1 f2, mm1.galOver_sup g1 g2, fun P hP x hx => ?_⟩
      rcases Finset.mem_insert.1 hP with rfl | h
      · exact k1 x ⟨hx.1, Gal_sup_le_left hx.2⟩
      · exact k2 P h x ⟨hx.1, Gal_sup_le_right hx.2⟩
  obtain ⟨N, f, gN, k⟩ := ex T tT
  refine ⟨N, f, gN, fun P hP x hx => ?_⟩
  obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (cT P hP)
  have y1 : g⁻¹ * x * g ∈ Gal K := mul_mem (mul_mem (inv_mem hg) hx.1.2) hg
  have y2 : g⁻¹ * x * g ∈ Gal N := by
    have := gN.2 g⁻¹ (Gal_bot _) x hx.2
    simpa using this
  have := nil_conj r hg y1 (k Q hQ _ ⟨⟨mem_Ine_smul.1 hx.1.1, y1⟩, y2⟩)
  simpa [mul_assoc] using this

theorem one_of_diag {ρ ρ' : Rep n (Ol l)} {H : Subgroup G} (iso : Iso H ρ' ρ) {x : G} (hx : x ∈ H)
    (d : ∀ i j, i ≠ j → (ρ' x).val i j = 0) (nil : IsNilpotent ((gen ρ x).val - 1)) : ρ x = 1 := by
  obtain ⟨X, hX⟩ := iso
  have inj : Function.Injective (algebraMap (Ol l) (Ql l)).mapMatrix (α := Matrix (Fin n) (Fin n) (Ol l)) :=
    Matrix.map_injective (FaithfulSMul.algebraMap_injective _ _)
  have n1 : IsNilpotent ((ρ x).val - 1) := by
    rw [← IsNilpotent.map_iff inj]
    have : (algebraMap (Ol l) (Ql l)).mapMatrix ((ρ x).val - 1) = (gen ρ x).val - 1 := by
      rw [map_sub, map_one]; rfl
    rw [this]; exact nil
  obtain ⟨k, hk⟩ := n1
  set M : Matrix (Fin n) (Fin n) (Ol l) := (ρ' x).val with hM
  have e1 : (ρ x).val - 1 = (X : Matrix (Fin n) (Fin n) (Ol l)) * (M - 1) * (X⁻¹ : _ˣ) := by
    rw [hX x hx]
    simp [mul_sub, sub_mul, hM]
  have hd : M - 1 = Matrix.diagonal fun i => M i i - 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.sub_apply, d i j h]; simp [h]
  have e2 : (M - 1) ^ k = 0 := by
    rw [e1, Units.conj_pow] at hk
    have := congrArg (fun Y => ((X⁻¹ : _ˣ) : Matrix (Fin n) (Fin n) (Ol l)) * Y * (X : Matrix (Fin n) (Fin n) (Ol l))) hk
    simpa [mul_assoc] using this
  have e3 : M = 1 := by
    rw [hd, Matrix.diagonal_pow] at e2
    have z : ∀ i, M i i - 1 = 0 := fun i => by
      have := congrFun (congrFun e2 i) i
      simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply] at this
      exact IsNilpotent.eq_zero ⟨k, this⟩
    have : M - 1 = 0 := by
      rw [hd]
      ext i j
      by_cases h : i = j
      · subst h; simp [z i]
      · simp [h]
    exact sub_eq_zero.1 this
  apply Units.ext
  rw [hX x hx, Units.val_mul, Units.val_mul, ← hM, e3]
  simp

theorem fermatFibre_conj_diagonal_on_cyclotomic {N u : ℕ} {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J) {k : Fld} {c : Qb} {P : Ideal Zb}
    (par : Par N n u) (hN : N.Prime) (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k) (ck : c ∈ k) (c0 : c ≠ 0)
    [P.IsPrime] (NP : (N : Zb) ∉ P) {φ : G} (hφ : IsFrob k P φ) (od : orderOf (GaloisComparison.qq k P : ZMod N) = n) :
    ∃ W : Rep n (Ol l), Iso (Gal k) W (F.R c 0) ∧ ∀ g ∈ Gal k ⊓ Gal (cyc N), ∀ a b, a ≠ b → (W g).val a b = 0 := by
  obtain ⟨θ, b, e, -, -, -, -, ind⟩ := F.fer k c fk k0 ck c0
  obtain ⟨σ, hσ⟩ := FrobeniusMonomialShape.exists_sig (u := u) hN par.np.pos NP hφ par.ord od
  obtain ⟨W, I, iso⟩ := ind σ hσ
  exact ⟨W, iso, fun g hg a b' h => FrobeniusMonomialShape.diag_cyc Gal_sup_le_right
    (fun i j m => FrobeniusMonomialShape.sig_inj hN par.ord (fun i => (hσ i).2) m) I hg.1 hg.2 a b' h⟩

end ClearedFamilyPolarisation
end DworkFamily
end
end
