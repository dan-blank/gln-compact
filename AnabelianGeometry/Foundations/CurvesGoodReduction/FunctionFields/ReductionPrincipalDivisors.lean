import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

noncomputable section

universe u

namespace PadicSections
namespace V

open B

theorem valuation_eq_one_of_mem_of_inv_mem₂₅ {F : Type u} [Field F] (B : ValuationSubring F) {x : F} (hx0 : x ≠ 0)
    (hx : x ∈ B) (hxi : x⁻¹ ∈ B) : B.valuation x = 1 := by
  have hu : IsUnit (⟨x, hx⟩ : B) :=
    ⟨⟨⟨x, hx⟩, ⟨x⁻¹, hxi⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩,
      rfl⟩
  exact (B.valuation_eq_one_iff _).1 hu

theorem valuation_const_eq_one_at_place₂ {E : Type u} [Field E] {F : Type u} [Field F] [Algebra E F]
    (V : HPlace E F) {c : E} (hc : c ≠ 0) : V.1.valuation (algebraMap E F c) = 1 := by
  refine valuation_eq_one_of_mem_of_inv_mem₂₅ V.1 ((map_ne_zero (algebraMap E F)).2 hc) (V.2.1 c) ?_
  rw [← map_inv₀]
  exact V.2.1 c⁻¹

theorem isDivOf_div_const {E : Type u} [Field E] {F : Type u} [Field F] [Algebra E F]
    {f : F} {D : HDiv E F} (hf : IsDivOf E F f D) {c : E} (hc : c ≠ 0) :
    IsDivOf E F (f / algebraMap E F c) D := by
  intro V t ht
  rw [map_div₀, valuation_const_eq_one_at_place₂ V hc, div_one]
  exact hf V t ht

end V
end PadicSections
