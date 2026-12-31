import Mathlib
import AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelationOnLevels

namespace PadicSections
namespace G

def KummerRelationTotalSecondToFirst : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ∀ (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l), IsPrimitiveRootSystem l z → IsPrimitiveRootSystem l z' →
    ∀ S : Subgroup (Gal ka₂ K₂ l), IsGeometricLevel S → ∀ a : ℕ,
    ∀ f ∈ Fix S, f ≠ 0 →
      ∃ f' ∈ Fix (partner al S), PrimePowerKummerRelation al z z' S a f f'

def MaxProLIsGalois : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], IsGalois K (M ka K l)

end G
end PadicSections
