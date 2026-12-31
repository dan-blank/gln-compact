import Mathlib
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Defs
import AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Defs

namespace PadicSections
namespace G
namespace CrossedHomLevelTransfer

section
variable {D P M M' : Type} [Group D] [Group P] [AddCommGroup M] [DistribMulAction D M]
  [AddCommGroup M'] [DistribMulAction D M']

theorem cross (π : P →* D) (φ : M →+ M') (hφ : ∀ (g : D) x, φ (g • x) = g • φ x)
    {f : P → M} (hf : IsCrossedHomThrough π f) : IsCrossedHomThrough π (fun g => φ (f g)) := by
  intro g h
  simp only [hf g h, map_add, hφ]

end

end CrossedHomLevelTransfer

end G
end PadicSections
