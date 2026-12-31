import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
def IsAlgebraicHeckeCharacterOf {k : Fld} [NumberField k] (ι : Ql l ≃+* ℂ) (χ : Gal k →* (Ql l)ˣ) (η : Hecke k) : Prop :=
  (∀ w, ∃ p q : ℤ, ∀ y, η.co w y = y ^ p * uC y ^ q) ∧
  (∀ P v hP ho, (l : Zb) ∉ P → ∀ (w : WW k P) (g : Gal k), (g : G) = w →
    (η.loc v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w) : ℂ) = ι (χ g)) ∧
  ForAlmostAllPrimes₂ fun P => ∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1
theorem IsAlgebraicHeckeCharacterOf.inv {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {χ : Gal k →* (Ql l)ˣ} {η} (h : IsAlgebraicHeckeCharacterOf ι χ η) :
    IsAlgebraicHeckeCharacterOf ι χ⁻¹ (η.pow (-1)) := by
  refine ⟨fun w => ?_, fun P v hP ho hl w g e => ?_, h.2.2.mono fun _ _ h g hg => by simp [h g hg]⟩
  · obtain ⟨p, q, h⟩ := h.1 w
    exact ⟨-p, -q, fun y => (show η.co w y ^ (-1 : ℤ) = _ by rw [h]; simp [mul_comm])⟩
  · have := h.2.1 P v hP ho hl w g e
    rw [Hecke.loc_apply] at this ⊢
    show ((η.χ _ ^ (-1 : ℤ) : ℂˣ) : ℂ) = _
    simp [this]
theorem isRep_cyclotomicTwist {H : Subgroup G} {R : Rep n (Ql l)} (hR : IsRepQ H R) (a : ℤ) : IsRepQ H (twE R a) :=
  ⟨fun x hx y hy => Units.ext (by
    rw [Units.val_mul, cyclotomicTwist_val₃, cyclotomicTwist_val₃, cyclotomicTwist_val₃, hR.1 x hx y hy, GaloisComparison.eps_mul, mul_zpow, smul_mul_smul_comm,
      Units.val_mul]), by
    simp only [cyclotomicTwist_val₃]
    exact (((GaloisComparison.eps_cont l).zpow₀ a fun g => .inl (eps_ne g)).continuousOn).smul hR.2⟩
variable (X : SolubleAutomorphy)
include X
theorem IsAlgebraicHeckeCharacterOf.ra {k : Fld} [NumberField k] [IsCMField k] {ι : Ql l ≃+* ℂ} {χ : Gal k →* (Ql l)ˣ} {η} (h : IsAlgebraicHeckeCharacterOf ι χ η)
    {π : Cusp k (Fin n)} (ra : π.IsRegularAlgebraic) : (π.tw η).IsRegularAlgebraic := by
  have key : ∀ τ, ∃ z : ℤ, (π.tw η).inf τ = (π.inf τ).map (· + (z : ℂ)) := fun τ => by
    have C : ∀ w, ∃ p q : ℤ, (π.tw η).parC w = (π.parC w).map fun a : ℤ × ℂ => (a.1 + (p - q), a.2 + ((p : ℂ) + q) / 2) := fun w =>
      (h.1 w).imp fun p h => h.imp fun q h => ((X.B.locInf k n π).2 w).2.2.1 η _ _ fun y => by
        have y0 := y.ne_zero
        have n0 : (‖(y : ℂ)‖ : ℂ) ≠ 0 := by simpa using y0
        rw [hecke_det_complexInclusion, h, chC, mul_div_cancel₀ _ two_ne_zero, ← Int.cast_add, Complex.cpow_intCast]
        simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, unitsConj_val]
        rw [show (starRingEnd ℂ) y = ‖(y : ℂ)‖ * ‖(y : ℂ)‖ / y by rw [eq_div_iff y0, ← sq, ← Complex.conj_mul']]
        simp only [div_zpow, mul_zpow, zpow_sub₀ y0, zpow_sub₀ n0, zpow_add₀ n0]
        have := zpow_ne_zero p n0; have := zpow_ne_zero q n0; have := zpow_ne_zero q y0
        field_simp
    rw [((X.K.wtOps k n _).1 τ).1, ((X.K.wtOps k n _).1 τ).1, embeddingParam_eq_embeddingCases, embeddingParam_eq_embeddingCases]
    rcases emb_tri τ with ⟨w, -⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact isEmptyElim w
    · obtain ⟨p, q, e⟩ := C w
      refine ⟨p, ?_⟩
      simp only [embeddingCases_complex, e, pz, Multiset.map_map, Function.comp]
      exact Multiset.map_congr rfl fun _ _ => by push_cast; ring
    · obtain ⟨p, q, e⟩ := C w
      refine ⟨q, ?_⟩
      simp only [embeddingCases_conj, e, pz, Multiset.map_map, Function.comp]
      exact Multiset.map_congr rfl fun _ _ => by push_cast; ring
  rw [(X.K.wtOps _ n _).2.2.2.1] at ra ⊢
  intro τ
  obtain ⟨M, h1, h2⟩ := ra τ
  obtain ⟨a, e⟩ := key τ
  refine ⟨M.map (· + a), h1.map (add_left_injective _), ?_⟩
  rw [e, h2, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ => by simp; ring
theorem IsAlgebraicHeckeCharacterOf.sat {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {χ : Gal k →* (Ql l)ˣ} {η} (h : IsAlgebraicHeckeCharacterOf ι χ η)
    (π : Cusp k (Fin n)) : ForAlmostAllPrimes₂ fun P => ∀ φ : Gal k, IsFrob k P φ → FC.sat ⟨k, inferInstance, π.tw η⟩ P =
      (FC.sat ⟨k, inferInstance, π⟩ P).map (· * ι (χ φ⁻¹)) := by
  refine (((X.K.satGal.1 n ⟨k, inferInstance, π⟩).and h.2.2).and (ae_off l Fact.out)).mono fun P hP u φ hφ => ?_
  have u1 := (sph_iff X.K _ P hP).1 (u.1.1 hP).1
  let x := ptk k P hP
  have := (GaloisRepresentationBasics.unramified_tensor_char (x := x) u1 ((X.W.rc.ch1 _ _).2 ⟨_, η.loc_cont x.v, rfl⟩) (c := ι (χ φ⁻¹)) (by simp)
    fun g hg => by
      have g2 : g ∈ Gal k := ((X.W.weil.le x).2 hg).2
      refine (subgroupExtendByZero_of_mem₂ _ hg).trans ((h.2.1 P _ hP _ u.2 ⟨g, hg⟩ ⟨g, g2⟩ rfl).trans ?_)
      have h1 := frob_dec hφ hg
      show _ = _ ^ (-deg k P g)
      generalize deg k P g = d at h1 ⊢
      have h2 := u.1.2 ((φ ^ d)⁻¹ * ⟨g, g2⟩) (by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]; exact mem_inertia_of_mem_localInertiaGroup h1)
      rw [map_mul, map_inv, inv_mul_eq_one, map_zpow] at h2
      rw [← h2]; simp).2
  rw [FC.sat, FC.sat, dif_pos hP, dif_pos hP, twistedParam_eq_shift X.K, twistedParam_eq_shift X.K, sat_shift' X.W.weil, sat_shift' X.W.weil]
  refine (congrArg _ ((congrArg _ ((X.K.parOps n x π).2.1 η)).trans this)).trans ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ => mul_right_comm _ _ _
theorem IsAlgebraicHeckeCharacterOf.aut {k : Fld} [NumberField k] [IsCMField k] {ι : Ql l ≃+* ℂ} {χ : Gal k →* (Ql l)ˣ} {η} (h : IsAlgebraicHeckeCharacterOf ι χ η)
    {R R' : Rep n (Ql l)} (e : ∀ g : Gal k, (R' g).val = (χ g : Ql l) • (R g).val) (a : AutW k ι R) : AutW k ι R' := by
  obtain ⟨π, ra, f⟩ := a.elim
  refine ⟨⟨k, inferInstance, π.tw η⟩, rfl, h.ra X ra, ((ForAlmostAllPrimes₂.and f (h.sat X π)).and h.2.2).mono fun P _ u =>
    ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩⟩
  · rw [e ⟨g, hg.2⟩, u.2 _ hg.1, u.1.1.1 g hg]; simp
  · rw [e ⟨_, inv_mem hφ.1⟩, u.1.2 ⟨φ, hφ.1⟩ hφ, ← Matrix.charpoly_map]
    have := GaloisRepresentationBasics.charpoly_smul₂ (A := (R φ⁻¹).val.map ι.toRingHom)
      (by rw [Matrix.charpoly_map]; exact u.1.1.2 φ hφ) (ι (χ (⟨φ, hφ.1⟩ : Gal k)⁻¹))
    refine Eq.trans (congrArg _ ?_) this
    ext i j; simp
    exact .inl (by rw [← map_inv₀, ← Units.val_inv_eq_inv_val, ← map_inv]; rfl)
omit X in
theorem semisimple_of_scalar_multiple {H : Subgroup G} {R R' : Rep n (Ql l)} (e : ∀ g ∈ H, ∃ c : Ql l, c ≠ 0 ∧ (R' g).val = c • (R g).val)
    (h : IsSemisimpleOn₂ H R) : IsSemisimpleOn₂ H R' := by
  have st : ∀ V : Submodule (Ql l) (Fin n → Ql l), (∀ g ∈ H, ∀ v ∈ V, (R' g).val *ᵥ v ∈ V) ↔
      ∀ g ∈ H, ∀ v ∈ V, (R g).val *ᵥ v ∈ V := fun V => forall₂_congr fun g hg => forall₂_congr fun v _ => by
    obtain ⟨c, c0, e⟩ := e g hg
    rw [e, Matrix.smul_mulVec, V.smul_mem_iff c0]
  intro V hV
  obtain ⟨V', a, b⟩ := h V ((st V).1 hV)
  exact ⟨V', (st V').2 a, b⟩
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
theorem pick {H E : Type} [Group H] [Field E] [CharZero E] {d : ℕ} {ρ ρ' : Fin d → H →* Mat n E}
    (h : ∀ i, Irred (ρ i)) (h' : ∀ i, GaloisRepresentationBasics.IsSemisimpleMatrixRep (ρ' i)) (e : ∀ g, ∑ i, trc (ρ i) g = ∑ i, trc (ρ' i) g) (i) :
    ∃ j, trc (ρ i) = trc (ρ' j) := by
  choose I fI m s r a c1 c2 c3 _ c5 using fun j => GaloisRepresentationBasics.IsSemisimpleMatrixRep.dc n _ (h' j)
  have tr : ∀ j g, trc (ρ' j) g = ∑ x, trc (s j x) g := fun j g => by
    rw [trc, ← mul_one (ρ' j g), ← c5 j, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc, c2, Matrix.trace_mul_cycle, c3, Matrix.one_mul, trc]
  have := multiset_eq_of_sum_irreducible_eq (M := Finset.univ.val.map fun i => trc (ρ i))
    (M' := Finset.univ.val.map fun x : Σ j, I j => trc (s x.1 x.2)) (by simpa using fun j => ⟨_, _, h j, rfl⟩)
    (fun _ h => by obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 h; exact ⟨_, _, c1 x.1 x.2, rfl⟩) (by
      funext g
      rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum, Finset.sum_apply, Finset.sum_apply, e,
        Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ => tr j g)
  obtain ⟨⟨j, x⟩, -, hx⟩ := Multiset.mem_map.1 (this ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  refine ⟨j, hx.symm.trans (funext fun g => ?_)⟩
  have hm : m j x = n := by simpa [trc] using congrFun hx 1
  have := c2 j x g
  have h3 := c3 j x
  rw [trc, trc, ← mul_one (ρ' j g), ← (Matrix.mul_eq_one_comm_of_equiv (finCongr hm)).1 h3, ← Matrix.mul_assoc, this,
    Matrix.trace_mul_cycle, h3, Matrix.one_mul]
theorem unitary_of_RACSDC {K : Type} [Field K] [NumberField K] [IsCMField K] {π : Cusp K (Fin n)} (h : π.IsRegularAlgebraicConjSelfDual) : π.Unitary := by
  obtain ⟨s, hs⟩ := π.2.1
  have h1 : Cen (π.cj (cc0 K)).1 s := fun φ hφ t g => by
    rw [ArthurClozelStrongLifting.cusp_conj_val] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, hs ψ hψ]
  have := π.dual.cen_unique (h.2 ▸ h1) (π.cen_dual hs)
  exact ⟨s, by have := congrArg Complex.re this; simp at this; linarith, hs⟩
variable (X : SolubleAutomorphy)
include X
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
