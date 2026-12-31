import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.PointsRanksFieldMaps

namespace PadicSections
namespace G

def ProLReconstructionHypotheses (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) : Prop :=
  l.Prime ∧ (l : ka₁) ≠ 0 ∧ (l : ka₂) ≠ 0 ∧ Nat.card ka₁ = Nat.card ka₂ ∧
    B.IsFunField ka₁ K₁ ∧ B.IsFunField ka₂ K₂ ∧
    ∀ (g : Gal ka₂ K₂ l) (j : ℕ), j ≤ 1 → (ActsAs ka₂ K₂ l g j ↔ ActsAs ka₁ K₁ l (al g) j)

end G

end PadicSections
