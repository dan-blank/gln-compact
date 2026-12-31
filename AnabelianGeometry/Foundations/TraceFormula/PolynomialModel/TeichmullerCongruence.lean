import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.UltrametricCongruence
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerPowerSums
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.WordOperator
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace TeichmullerCongruence

open Polynomial KummerReductionSourceData PadicNormCongruence TeichmullerPowerSums WordOperatorPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p
local notation "kb" => AlgebraicClosure k

theorem norm_teichmuller_neg_one_add_one_lt_one (om : TeichmullerMapData k p) (hA : IsAdditiveModMaximalIdeal om) : ‖om.om (-1) + 1‖ < 1 := by
  have h := hA 1 (-1)
  rw [add_neg_cancel, om.zero, teichmuller_one₂] at h
  have e : (0 : 𝕂) - 1 - om.om (-1) = -(om.om (-1) + 1) := by ring
  rwa [e, norm_neg] at h

theorem norm_teichmullerMap_sub_sub_lt_one (om : TeichmullerMapData k p) (hA : IsAdditiveModMaximalIdeal om) (y γ : kb) :
    ‖(om.om y - om.om γ) - om.om (y - γ)‖ < 1 := by
  have h1 := hA y (-γ)
  rw [← sub_eq_add_neg] at h1
  have hg : om.om (-γ) = om.om (-1) * om.om γ := by rw [← om.mul, neg_one_mul]
  have e : (om.om y - om.om γ) - om.om (y - γ) =
      -(om.om (y - γ) - om.om y - om.om (-γ)) - (om.om (-1) + 1) * om.om γ := by rw [hg]; ring
  rw [e]
  refine lt_of_le_of_lt (ultrametric_norm_sub_le_max₁₅ _ _) (max_lt ?_ ?_)
  · rwa [norm_neg]
  · rw [norm_mul]
    calc ‖om.om (-1) + 1‖ * ‖om.om γ‖ ≤ ‖om.om (-1) + 1‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_teichmuller_le_one₄ om γ) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact norm_teichmuller_neg_one_add_one_lt_one om hA

theorem base (om : TeichmullerMapData k p) (hA : IsAdditiveModMaximalIdeal om) [CharP k p] {r : ℕ} (hr : 1 ≤ r) {y γ : kb}
    (hy : y ^ (p ^ r) = y) (hγ : γ ^ (p ^ r) = γ) :
    ‖(om.om y - om.om γ) - om.om (y - γ)‖ ≤ ‖(p : 𝕂)‖ := by
  have hβ : ‖om.om y - om.om γ‖ ≤ 1 := (ultrametric_norm_sub_le_max₁₅ _ _).trans (max_le (norm_teichmuller_le_one₄ om y) (norm_teichmuller_le_one₄ om γ))
  refine upgrade (norm_teichmuller_le_one₄ om _) hβ hr ?_ ?_ (norm_teichmullerMap_sub_sub_lt_one om hA y γ)
  · rw [← teichmuller_pow, sub_pow_char_pow, hy, hγ]
  · have h := norm_add_pow_prime_pow_sub_le hβ (norm_teichmuller_le_one₄ om γ) r
    rw [sub_add_cancel, ← teichmuller_pow, hy, ← teichmuller_pow, hγ] at h
    have e : (om.om y - om.om γ) ^ p ^ r - (om.om y - om.om γ) =
        -(om.om y - (om.om y - om.om γ) ^ p ^ r - om.om γ) := by ring
    rwa [e, norm_neg]

end TeichmullerCongruence
end Hzk
end G
end PadicSections
