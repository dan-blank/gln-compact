import Mathlib
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.StableSpaceStatements
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.PsiOnDecomposition

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt]

theorem bijOn_image {X Y : Type} {g : X → Y} (hg : Function.Injective g) {φ : X → X} {f : Y → Y}
    (hc : ∀ x, f (g x) = g (φ x)) {s : Set X} (hb : Set.BijOn φ s s) : Set.BijOn f (g '' s) (g '' s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨φ x, hb.mapsTo hx, (hc x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
    rw [hc, hc] at h
    rw [hb.injOn hx hx' (hg h)]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', rfl⟩ := hb.surjOn hx
    exact ⟨g x', ⟨x', hx', rfl⟩, hc x'⟩

end InverseFrobeniusLinearOrders
end G
end PadicSections
