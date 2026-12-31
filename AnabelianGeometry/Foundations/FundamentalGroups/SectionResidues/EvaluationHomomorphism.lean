import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Parts.Part01

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem CRdSixC2SecResValOmXi_uniq {A K : Type} [Field A] [Field K] [Algebra A K] (P : HPlace A K)
    (b : K) (c c' : A) (h : P.1.valuation (b - algebraMap A K c) < 1)
    (h' : P.1.valuation (b - algebraMap A K c') < 1) : c = c' := by
  by_contra hne
  have hsub : c' - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h2 : P.1.valuation (algebraMap A K (c' - c)) < 1 := by
    have : algebraMap A K (c' - c) = (b - algebraMap A K c) - (b - algebraMap A K c') := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  have hu : algebraMap A K (c' - c)⁻¹ ∈ P.1 := P.2.1 _
  have hv : P.1.valuation (algebraMap A K (c' - c)⁻¹) ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr hu
  have h3 : P.1.valuation (algebraMap A K (c' - c) * algebraMap A K (c' - c)⁻¹) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le h2 hv
  rw [← map_mul, mul_inv_cancel₀ hsub, map_one, map_one] at h3
  exact lt_irrefl _ h3

end G
end PadicSections
