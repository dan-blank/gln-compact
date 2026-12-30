module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.ComplexCharacteristics
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ProportionalThetaConstants

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def LevelTwoGenerator (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 (2 • B) 0 1) ∨
    (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 0 (2 • B) 1) ∨
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ CongruentOne 2 U ∧
      γ = fromBlocks U 0 0 (U⁻¹)ᵀ

end AbcNumberFields.ThetaHeights
