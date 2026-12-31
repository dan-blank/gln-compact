import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelation

noncomputable section

namespace PadicSections
namespace G

variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def IsConstM {ka K : Type} [Finite ka] [Field K] {l : ℕ} (c : M ka K l) : Prop :=
  (c : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K)

end G
end PadicSections

end
