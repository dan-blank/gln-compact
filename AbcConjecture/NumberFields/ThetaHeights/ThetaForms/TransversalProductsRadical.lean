module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaForms.ReductionAndIntegrality
public import AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.UpperBounds
public import AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.FiniteFourierTransform
public import AbcConjecture.NumberFields.Preliminaries.Matrix.DeterminantBounds
public import AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def IsParityTransversal {M : ℕ} (σ : Characteristic g 2 → Characteristic g M) : Prop :=
  ∀ s j, ((σ s).1 j : ℕ) % 2 = s.1 j ∧ ((σ s).2 j : ℕ) % 2 = s.2 j

def transversalElement (M : ℕ) (σ : Characteristic g 2 → Characteristic g M) : modularRing g M :=
  ∏ s, ⟨thetaNull M (σ s), thetaNull_mem_modularRing M (σ s)⟩

end AbcNumberFields.ThetaHeights
