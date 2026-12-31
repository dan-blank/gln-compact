import Mathlib
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import AnabelianGeometry.Foundations.Curves.SClassGroup.PlacesBoundedDegree

noncomputable section

namespace PadicSections
namespace G
namespace ClosureZerosFinite

open B

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem finite_places_valuation_lt_one₆ (hK : B.IsFunField ka K) {y : K} (hy : y ≠ 0) :
    {V : B.HPlace ka K | V.1.valuation y < 1}.Finite := by
  by_cases ht : Transcendental ka y
  · exact finite_zeros_of_transcendental hK ht
  · obtain ⟨c, rfl⟩ := hK.2.2 y (not_not.1 ht)
    have hc : c ≠ 0 := by rintro rfl; simp at hy
    refine Set.finite_empty.subset ?_
    intro V hV
    have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
    rw [map_inv₀, map_inv₀] at h1
    have h0 : V.1.valuation (algebraMap ka K c) ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    exact absurd ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h1) (not_le.2 hV)

theorem pole_fin (hK : B.IsFunField ka K) (y : K) : {V : B.HPlace ka K | y ∉ V.1}.Finite := by
  by_cases hy : y = 0
  · subst hy; exact Set.finite_empty.subset fun V hV => hV V.1.zero_mem
  · refine (finite_places_valuation_lt_one₆ hK (inv_ne_zero hy)).subset ?_
    intro V hV
    simp only [Set.mem_ofPred_eq] at hV ⊢
    rw [← V.1.valuation_le_one_iff, not_le] at hV
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hV

def Bad (a : HE.Cl K) : Set (ValuationSubring K) :=
  {s | ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u = s ∧ u.valuation a < 1}

theorem aeval_mem (u : ValuationSubring (HE.Cl K)) {a : HE.Cl K} (ha : a ∈ u) (Q : Polynomial K)
    (hQ : ∀ i, algebraMap K (HE.Cl K) (Q.coeff i) ∈ u) : Polynomial.aeval a Q ∈ u := by
  rw [Polynomial.aeval_eq_sum_range]
  refine u.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact u.mul_mem _ _ (hQ i) (u.pow_mem ha _)

end ClosureZerosFinite
end G
end PadicSections
