import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.ValuationSubringLemmas
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section
namespace PadicSections
namespace G

theorem valuation_comap_ringHom_lt_one_iff {E E' : Type} [Field E] [Field E'] (f : E →+* E')
    (W : ValuationSubring E') (x : E) :
    (W.comap f).valuation x < 1 ↔ W.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_mul_ne_one, valuation_lt_one_iff_mem_and_mul_ne_one]
  constructor
  · rintro ⟨hx, hne⟩
    refine ⟨hx, fun y hy hxy => ?_⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp at hxy
    have hyx : y = f x⁻¹ := by
      rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right hxy
    refine hne x⁻¹ ?_ (mul_inv_cancel₀ hx0)
    show f x⁻¹ ∈ W
    rw [← hyx]; exact hy
  · rintro ⟨hx, hne⟩
    refine ⟨hx, fun y hy hxy => hne (f y) hy ?_⟩
    rw [← map_mul, hxy, map_one]

end G
end PadicSections
