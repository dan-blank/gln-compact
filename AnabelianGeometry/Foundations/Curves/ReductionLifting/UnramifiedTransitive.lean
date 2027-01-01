import Mathlib
import AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V

theorem exists_place_comap_eq₅ {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F]
    [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] (Q : HPlace K F) :
    ∃ P : HPlace K F', P.1.comap (algebraMap F F') = Q.1 := by
  obtain ⟨V, hV⟩ := (LocalSubring.map (algebraMap F F') Q.1.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have himg : ∀ x ∈ Q.1, algebraMap F F' x ∈ V := fun x hx =>
    hle ⟨x, hx, rfl⟩
  have hcomap : V.comap (algebraMap F F') = Q.1 := by
    ext x
    rw [ValuationSubring.mem_comap]
    refine ⟨fun hx => ?_, himg x⟩
    by_contra hxQ
    have hx0 : x ≠ 0 := fun h => hxQ (h ▸ Q.1.zero_mem)
    have hinv : x⁻¹ ∈ Q.1 := (Q.1.mem_or_inv_mem x).resolve_left hxQ
    let y : (LocalSubring.map (algebraMap F F') Q.1.toLocalSubring).toSubring :=
      ⟨algebraMap F F' x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
    have hu : IsUnit (Subring.inclusion hle y) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F F' x, hx⟩, Subtype.ext ?_⟩
      change algebraMap F F' x⁻¹ * algebraMap F F' x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hu' : IsUnit y := hloc.map_nonunit y hu
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hu'
    obtain ⟨w, hw, hwz⟩ := z.2
    have : algebraMap F F' x⁻¹ * algebraMap F F' w = 1 := by
      have := congrArg Subtype.val hz
      simp only [Subring.coe_mul, Subring.coe_one] at this
      rw [hwz]; exact this
    rw [← map_mul, ← map_one (algebraMap F F')] at this
    have h2 := (algebraMap F F').injective this
    have : w = x := by
      field_simp at h2; exact h2
    exact hxQ (this ▸ hw)
  refine ⟨⟨V, fun c => ?_, fun h => Q.2.2 ?_⟩, hcomap⟩
  · rw [IsScalarTower.algebraMap_apply K F F']; exact himg _ (Q.2.1 c)
  · rw [← hcomap, h]; rfl

end G
end PadicSections
