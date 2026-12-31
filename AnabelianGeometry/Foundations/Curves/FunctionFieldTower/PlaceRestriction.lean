import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelation
import AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace G

theorem exists_valuationSubring_comap_eq₁₃ {E L : Type} [Field E] [Field L] [Algebra E L]
    (W : ValuationSubring E) : ∃ V : ValuationSubring L, V.comap (algebraMap E L) = W := by
  let g : W →+* L := (algebraMap E L).comp W.subtype
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing g
  refine ⟨V, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hfx
    by_contra hxW
    have hx0 : x ≠ 0 := by rintro rfl; exact hxW W.zero_mem
    have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxW
    let y : W := ⟨x⁻¹, hinv⟩
    have hu : IsUnit (g.codRestrict V.toSubring hV y) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap E L x, hfx⟩, Subtype.ext ?_⟩
      show algebraMap E L x⁻¹ * algebraMap E L x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    obtain ⟨z, hz⟩ := (isUnit_of_map_unit _ y hu).exists_right_inv
    have hz' : (x⁻¹ : E) * (z : E) = 1 := congrArg Subtype.val hz
    have : (z : E) = x := by
      rw [inv_mul_eq_iff_eq_mul₀ hx0, mul_one] at hz'
      exact hz'
    exact hxW (this ▸ z.2)
  · intro hx
    exact hV ⟨x, hx⟩

end G
end PadicSections

end
