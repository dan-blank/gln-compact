import Mathlib
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.GaloisSubfield
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.ResidueConstants
import AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy
import AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive

noncomputable section

namespace PadicSections
namespace G
namespace InertiaElementLift

open GeometricTowerFields

theorem exists_over {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (W : ValuationSubring F) : ∃ V : ValuationSubring F', V.comap (algebraMap F F') = W := by
  obtain ⟨V, hV⟩ := (LocalSubring.map (algebraMap F F') W.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have himg : ∀ x ∈ W, algebraMap F F' x ∈ V := fun x hx =>
    hle ⟨x, hx, rfl⟩
  have hcomap : V.comap (algebraMap F F') = W := by
    ext x
    rw [ValuationSubring.mem_comap]
    refine ⟨fun hx => ?_, himg x⟩
    by_contra hxQ
    have hx0 : x ≠ 0 := fun h => hxQ (h ▸ W.zero_mem)
    have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxQ
    let y : (LocalSubring.map (algebraMap F F') W.toLocalSubring).toSubring :=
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
  exact ⟨V, hcomap⟩

end InertiaElementLift
end G
end PadicSections
