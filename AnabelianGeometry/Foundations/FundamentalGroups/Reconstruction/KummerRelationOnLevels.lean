import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelation

noncomputable section

namespace PadicSections
namespace G

section Kum
variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def IsGeometricLevel {ka K : Type} [Finite ka] [Field K] {l : ℕ} (S : Subgroup (Gal ka K l)) : Prop :=
  ∃ H, IsOpenSub H ∧ S = H ⊓ Delta ka K l

end Kum

end G
end PadicSections

end
