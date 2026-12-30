import AbelianVarieties.EllipticCurves.ExtensionFieldPoints

namespace Map
open Polynomial IsLocalRing
open scoped Classical
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ]
  {w : Valuation L Γ} {B : ValuationSubring L} {ϖ : L} {σ : Gal(L/K)} {i : ℕ}

variable (w ϖ) in
def IsUnif : Prop := ϖ ≠ 0 ∧ w ϖ < 1 ∧ ∀ x ≠ 0, ∃ n : ℤ, w x = w ϖ ^ n

lemma IsUnif.pos (hϖ : IsUnif w ϖ) : 0 < w ϖ := w.pos_iff.2 hϖ.1

lemma IsUnif.lt_one_iff (hϖ : IsUnif w ϖ) {x : L} : w x < 1 ↔ w x ≤ w ϖ := by
  refine ⟨fun h => ?_, fun h => h.trans_lt hϖ.2.1⟩
  obtain rfl | h0 := eq_or_ne x 0
  · simp
  obtain ⟨n, hn⟩ := hϖ.2.2 x h0
  rw [hn, zpow_lt_one_iff_right_of_lt_one₀ hϖ.pos hϖ.2.1] at h
  simpa [hn] using zpow_le_zpow_right_of_le_one₀ hϖ.pos hϖ.2.1.le (show 1 ≤ n from h)

variable (hw : ∀ x, x ∈ B ↔ w x ≤ 1)
include hw

lemma mem_maximalIdeal_iff {b : B} : b ∈ maximalIdeal B ↔ w b < 1 := by
  obtain rfl : B = w.valuationSubring := SetLike.ext hw
  exact Valuation.mem_maximalIdeal_iff ..

lemma mem_ramGroup_zero : σ ∈ ramGroup K B 0 ↔ ∀ x, w x ≤ 1 → w (σ x - x) < 1 := by
  simp only [ramGroup, Set.mem_ofPred_eq, zero_add, pow_one, mem_maximalIdeal_iff hw, hw]
  exact forall₂_congr fun x _ => ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨⟨_, (hw _).2 h.le⟩, h, rfl⟩⟩

variable [FiniteDimensional K L]

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [PerfectField (ResidueField R)] [Algebra R K] [IsFractionRing R K] {π : R} (hπ : Irreducible π)
  (hB : ∀ x : K, algebraMap K L x ∈ B ↔ x ∈ (algebraMap R K).range)
include hB

open IsDedekindDomain HeightOneSpectrum in
omit hw [FiniteDimensional K L] [PerfectField (ResidueField R)] in
lemma exists_prime (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
    [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L] [IsFractionRing S L]
    [Algebra.IsIntegral R S] : ∃ 𝔓 : HeightOneSpectrum S,
      𝔓.asIdeal.LiesOver (maximalIdeal R) ∧ valuationSubringAtPrime L 𝔓 = B := by
  have hR (r : R) : algebraMap R L r ∈ B := by
    rw [IsScalarTower.algebraMap_apply R K L]
    exact (hB _).2 ⟨r, rfl⟩
  let : Algebra R B := ((algebraMap R L).codRestrict B hR).toAlgebra
  have : IsScalarTower R B L := .of_algebraMap_eq fun _ => rfl
  have hS (s : S) : algebraMap S L s ∈ B :=
    (IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := R) s).map
      (IsScalarTower.toAlgHom R S L)).tower_top).elim fun (b : B) e => e ▸ b.2
  let P := (maximalIdeal B).comap ((algebraMap S L).codRestrict B hS)
  have hP {s : S} : s ∈ P ↔ B.valuation (algebraMap S L s) < 1 := B.valuation_lt_one_iff _
  have unit {r : R} (h0 : r ≠ 0) (h : (algebraMap R L r)⁻¹ ∈ B) : IsUnit r := by
    rw [IsScalarTower.algebraMap_apply R K L, ← map_inv₀, hB] at h
    obtain ⟨s, hs⟩ := h
    exact .of_mul_eq_one s (IsFractionRing.injective R K (by simp [hs, h0]))
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have lies : P.LiesOver (maximalIdeal R) := ⟨(maximalIdeal.isMaximal R).eq_of_le
    (Ideal.IsPrime.ne_top inferInstance) fun r hr => hP.2 <| by
      rw [← IsScalarTower.algebraMap_apply]
      by_contra! h
      exact hr (unit (by rintro rfl; simp at h) (by
        rwa [← B.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_one.trans_le h)]))⟩
  have := FaithfulSMul.trans R K L
  have := FaithfulSMul.tower_bot R S L
  refine ⟨⟨P, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot
    (IsDiscreteValuationRing.not_a_field R) P⟩, lies, ValuationSubring.eq_of_le_of_ne_top _ ?_
    fun h => hπ.not_isUnit (unit hπ.ne_zero (h ▸ trivial))⟩
  rintro _ ⟨a, s, hs, rfl⟩
  have := not_lt.1 (mt hP.2 hs)
  refine mul_mem (hS a) ?_
  rwa [← B.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_one.trans_le this)]

omit hw in
theorem isDiscreteValuationRing [Algebra.IsSeparable K L] :
    ∃ _ : IsDiscreteValuationRing B, PerfectField (ResidueField B) := by
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun _ => rfl
  have := integralClosure.isDedekindDomain R K L
  have := integralClosure.isFractionRing_of_finite_extension (A := R) K L
  obtain ⟨𝔓, _, rfl⟩ := exists_prime hB (integralClosure R L)
  have := 𝔓.isMaximal
  let := Ideal.Quotient.field 𝔓.asIdeal
  let : Algebra (ResidueField R) (_ ⧸ 𝔓.asIdeal) := Ideal.Quotient.algebraOfLiesOver ..
  have : Algebra.IsAlgebraic (ResidueField R) (_ ⧸ 𝔓.asIdeal) :=
    inferInstanceAs (Algebra.IsAlgebraic (R ⧸ maximalIdeal R) _)
  have := Algebra.IsAlgebraic.perfectField (ResidueField R) (L := _ ⧸ 𝔓.asIdeal)
  exact ⟨IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ 𝔓.ne_bot _,
    .of_ringEquiv (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔓.asIdeal _)⟩

variable [IsGalois K L]

variable (hϖ : IsUnif w ϖ)
include hϖ

end Map
