import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

def ValuationSubringExtends : Prop :=
  ∀ (M L : Type) [Field M] [Field L] (f : M →+* L) (W : ValuationSubring M),
    ∃ w : ValuationSubring L, W = w.comap f

theorem facInDExt_holds : ValuationSubringExtends := by
  intro M L _ _ f W
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp W.subtype)
  refine ⟨A, le_antisymm (fun x hx => hA ⟨x, hx⟩) ?_⟩
  intro x hx
  by_contra hxW
  have hx0 : x ≠ 0 := fun h => hxW (h ▸ W.zero_mem)
  have hi : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxW
  have hfx : f x ∈ A := hx
  have hu : IsUnit ((f.comp W.subtype).codRestrict A.toSubring hA ⟨x⁻¹, hi⟩) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨f x, hfx⟩, Subtype.ext ?_⟩
    simp [hx0]
  have hu' := hloc.map_nonunit _ hu
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu'
  have : (y : M) = x := by
    have h1 := congrArg Subtype.val hy
    simp at h1
    field_simp at h1
    exact h1
  exact hxW (this ▸ y.2)

end FiniteSupportSections
end G
end PadicSections
