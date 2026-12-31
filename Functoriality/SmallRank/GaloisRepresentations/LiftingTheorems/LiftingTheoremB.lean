import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Functoriality.SmallRank.GaloisRepresentations.Patching.TypeAndCoefficientField
import Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Transfer
import Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting
namespace LiftBaseChangeFields
open PolarisedDeformation
variable {l n : ℕ} [Fact l.Prime]

lemma big_iso {K : Fld} {r s : Rep n (kl l)} (i : AutomorphyLiftingStatement.Iso (Gal K) r s) (b : Big K r) : Big K s := by
  refine ⟨mm1.irr_iso (mm1.iso_mono inf_le_left i) b.1, ?_, b.2.2⟩
  obtain ⟨X, hX⟩ := i
  have e : s '' (Gal K ⊓ Gal (cyc l) : Subgroup G) =
      (fun g => X * g * X⁻¹) '' (r '' (Gal K ⊓ Gal (cyc l) : Subgroup G)) := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨r g, ⟨g, hg, rfl⟩, (hX g hg.1).symm⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, hX g hg.1⟩
  rw [e]
  exact TameTaylorWilesSystems.Ad.adequate_conj _ X b.2.1

lemma box_up {K K' : Fld} [FiniteDimensional ℚ K] [FiniteDimensional ℚ K'] (h : K ≤ K') {P : Ideal Zb}
    (hs : loc K P ≤ Gal K') {m b : ℕ} {R : Rep m (Ol l)} (hB : TameTaylorWilesSystems.Box m b K P R) : TameTaylorWilesSystems.Box m b K' P R := by
  have e := hu.loc_eq h hs
  obtain ⟨⟨⟨-, h1, h2, h3⟩, h4⟩, M, ⟨⟨-, h5, h6, h7⟩, h8⟩, h9⟩ := hB
  refine ⟨⟨⟨inferInstance, h1, h2, e.symm ▸ h3⟩, fun j hj => ?_⟩, M, ⟨⟨inferInstance, h5, h6, e.symm ▸ h7⟩, fun j hj => ?_⟩, h9⟩
  · have := h4 j hj; simp only [PadicHodge.localGaloisComap, e] at this ⊢; exact this
  · have := h8 j hj; simp only [PadicHodge.localGaloisComap, e] at this ⊢; exact this

lemma ne_of_primes {P : Ideal Zb} (hP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (h1 : (p : Zb) ∈ P) (h2 : (q : Zb) ∈ P) : False := by
  have c : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 ne)
  obtain ⟨a, b, e⟩ := c
  have : (1 : Zb) ∈ P := by
    have e' : ((a : Zb)) * (p : Zb) + (b : Zb) * (q : Zb) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
    rw [← e']
    exact P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h2)
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)

lemma first (hB : T.BfF) (hIm : H.ImUp) {K : Fld} {R : Rep n (Ol l)} (fd : Fd K) (rep : IsRep (Gal K) R)
    (big : Big K (red R)) :
    ∃ X K₁ : Fld, FiniteDimensional ℚ X ∧ cyc l ≤ X ∧ (∀ g ∈ Gal X, red R g = 1) ∧ FieldTower₃ K K₁ ∧ IsDefiniteUnitaryBaseField l n K₁ ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K₁) ∧ Big K₁ (red R) := by
  obtain ⟨X, fX, gX, KX, tX, cX, hX⟩ := hIm l n K R fd rep
  have gX' : GalOver (kp K) X := ⟨(inf_le_left : kp K ≤ K).trans KX, fun g hg => gX.2 g (Gal_bot _)⟩
  obtain ⟨K₁, t, -, dj, bf, hl⟩ := (hB l n K Fact.out).2.2 X fd fX gX'
  have le := mh1.le_of_fieldTower₃ t
  obtain ⟨e, -, ir⟩ := hX X K₁ le_rfl le dj
  exact ⟨X, K₁, fX, cX, tX, t, bf, hl, ir big.1, e ▸ big.2.1, fun h z hz => le (big.2.2 h z hz)⟩

lemma second (hB : T.BfF) (hT : T.Tow) {K N : Fld} {R : Rep n (Ol l)} {B : Finset ℕ} (fd : Fd K) (bf : IsDefiniteUnitaryBaseField l n K)
    (rep : IsRep (Gal K) R) (big : Big K (red R)) (lB : l ∉ B) (fN : FiniteDimensional ℚ N) :
    ∃ K', FieldTower₃ K K' ∧ Fd K' ∧ IsDefiniteUnitaryBaseField l n K' ∧ (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K' P ∧ loc K P ≤ Gal K') ∧
      Big K' (red R) ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl K' P ∧ loc K' P ≤ Gal N := by
  obtain ⟨K', t, fd', h1, h2, h3, -⟩ := hT l n K N R B {l} fd rep fN (by simpa using lB)
  refine ⟨K', t, fd', (hB l n K Fact.out).1 K' bf t, fun P hP hl => h2 P hP fun o => o l (by simp) Fact.out hl,
    h3 big, h1⟩

def PlacesOver₄ (B : Finset ℕ) : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P}

lemma dv_Ub_of_forall_spl {K : Fld} {B : Finset ℕ} (lB : l ∉ B) (hs : ∀ P ∈ PlacesOver₄ B, Spl K P) : IsSplitPlaceSetAwayFromEll l K (PlacesOver₄ B) := by
  refine ⟨fun P h => h.1, hs, fun P h hl => ?_, ⟨B, fun P h => h.2⟩, fun P h g _ => ⟨LocalLiftingRing.smul_max g h.1, ?_⟩⟩
  · apply h.2
    intro p hp pp m
    exact ne_of_primes h.1 pp Fact.out (fun e : p = l => lB (e ▸ hp)) m hl
  · exact fun o => h.2 fun p hp pp m => o p hp pp (mh1.nat_mem_smul.2 m)

theorem exists_jordanType_data (hTG : TameTaylorWilesSystems.T.TameGal) (hFl : K.Fl) (hJ : DworkFamily.T.UnipotentJordanForm) {K : Fld} {U : Set (Ideal Zb)} {R r : Rep n (Ol l)}
    (fd : Fd K) (dU : IsSplitPlaceSetAwayFromEll l K U) (nl : n < l) (cU : ∀ P ∈ U, loc K P ≤ Gal (cyc l))
    (tr : ∀ P ∈ U, ∀ g ∈ loc K P, red r g = 1)
    (nil : ∀ P ∈ U, ∀ x ∈ Ine P ⊓ Gal K, IsNilpotent ((gen R x).val - 1)) :
    ∃ Y : TameTypeData l n, Y.Ok K ∅ (red r) ∧ Y.U K = U ∧ ∀ P ∈ Y.T, TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (fun _ => 1) (gen R (Y.τ P)).val ∧
      TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val := by
  have fK : FiniteDimensional ℚ K := fd.1.fd
  obtain ⟨B, hB⟩ := dU.fin
  obtain ⟨T, rT, tT, cT⟩ := mh1.reps_of hFl (F := kp K) (S := U) (B := B) fd.1.tr.1
    (fun P hP => ⟨dU.max P hP, hB P hP⟩)
  have place : ∀ P, ∃ (s : ℕ) (nf : Fin s → ℕ) (τ : G) (cc : Fin s → Ql l), P ∈ U → TameTaylorWilesSystems.GeneratesProLInertia l K P τ ∧
      ∑ j, nf j = n ∧ (∀ j, 0 < nf j) ∧ Function.Injective cc ∧
      (∀ j, cc j ^ TameTaylorWilesSystems.residueFieldCard₃ K P = cc j ∧ ‖cc j - 1‖ < 1) ∧
      TameTaylorWilesSystems.JordanTypeEquations nf (fun _ => 1) (gen R τ).val ∧ TameTaylorWilesSystems.Exact nf (gen R τ).val := fun P => by
    by_cases h : P ∈ U
    · obtain ⟨τ, hτ⟩ := (hTG l 0 (⊥ : Cf l) K P ⟨fK, dU.max P h, dU.ne P h⟩ inferInstance).1
      obtain ⟨s, m, pos, sum, te, ex⟩ := hJ l n (gen R τ).val (nil P h τ hτ.1)
      have hs : s ≤ n := by
        rw [← sum]
        calc s = ∑ _j : Fin s, 1 := by simp
          _ ≤ ∑ j, m j := Finset.sum_le_sum fun j _ => pos j
      refine ⟨s, m, τ, fun j => RankTwoModularityLifting.PrimeTypeCoefficientField.zt l ^ j.val, fun _ => ⟨hτ, sum, pos, fun i j e => ?_, fun j => ?_, te, ex⟩⟩
      · exact Fin.ext (RankTwoModularityLifting.PrimeTypeCoefficientField.isPrimitiveRoot_zt.pow_inj (lt_of_lt_of_le i.2 (hs.trans nl.le)) (lt_of_lt_of_le j.2 (hs.trans nl.le)) e)
      · have hy : (RankTwoModularityLifting.PrimeTypeCoefficientField.zt l ^ j.val) ^ l = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, RankTwoModularityLifting.PrimeTypeCoefficientField.isPrimitiveRoot_zt.pow_eq_one, one_pow]
        have hq : TameTaylorWilesSystems.residueFieldCard₃ K P % l = 1 % l := PolarisedDeformation.th3.q_mod fK (dU.max P h) (dU.ne P h) (cU P h)
        refine ⟨?_, TameTaylorWilesSystems.RootOfUnityCharacter₂.close_one (N := 1) (by rwa [pow_one])⟩
        rw [pow_eq_pow_mod _ hy, hq, ← pow_eq_pow_mod _ hy, pow_one]
    · exact ⟨0, Fin.elim0, 1, Fin.elim0, fun z => (h z).elim⟩
  choose sf nf τ cc hY using place
  let Y : TameTypeData l n := ⟨T, sf, nf, τ, cc⟩
  have hU : Y.U K = U := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out h
      exact dU.inv Q (tT Q hQ) g hg
    · exact cT P
  refine ⟨Y, ⟨rT, hU.symm ▸ dU, Set.empty_disjoint _, fun P hP => cU P (tT P hP), fun P hP => tr P (tT P hP),
    fun P hP => (hY P (tT P hP)).2.1, fun P hP => (hY P (tT P hP)).2.2.1, fun P hP => (hY P (tT P hP)).1,
    fun P hP => (hY P (tT P hP)).2.2.2.1, fun P hP => (hY P (tT P hP)).2.2.2.2.1⟩, hU,
    fun P hP => (hY P (tT P hP)).2.2.2.2.2⟩

end LiftBaseChangeFields
end AutomorphyLifting
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation
namespace LiftBaseChangeFields
variable {l n : ℕ} [Fact l.Prime]

lemma natCast_notMem_of_mem_Ub {B : Finset ℕ} (lB : l ∉ B) {P : Ideal Zb} (h : P ∈ PlacesOver₄ B) : (l : Zb) ∉ P := fun hl =>
  h.2 fun p hp pp m => ne_of_primes h.1 pp Fact.out (fun e : p = l => lB (e ▸ hp)) m hl

lemma repIso_symm₃ {A : Type} [CommRing A] {H : Subgroup G} {r r' : Rep n A} (h : AutomorphyLiftingStatement.Iso H r r') : AutomorphyLiftingStatement.Iso H r' r := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩

lemma repIso_trans₂ {A : Type} [CommRing A] {H : Subgroup G} {r r' r'' : Rep n A} (h : AutomorphyLiftingStatement.Iso H r r')
    (h' : AutomorphyLiftingStatement.Iso H r' r'') : AutomorphyLiftingStatement.Iso H r r'' := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Y, hY⟩ := h'
  exact ⟨Y * X, fun g hg => by rw [hY g hg, hX g hg]; group⟩

lemma dec_up {K K' : Fld} {P : Ideal Zb} (h : Dec P ≤ Gal K) (h2 : loc K P ≤ Gal K') : Dec P ≤ Gal K' :=
  fun g hg => h2 ⟨hg, h hg⟩

lemma off_of {B₁ : Finset ℕ} {P : Ideal Zb} (o : Off (B₁.erase l) P) (hl : (l : Zb) ∉ P) : Off B₁ P :=
  fun p hp pp m => o p (Finset.mem_erase.2 ⟨fun e => hl (e ▸ m), hp⟩) pp m

end LiftBaseChangeFields
open LiftBaseChangeFields

end AutomorphyLifting
end
end
