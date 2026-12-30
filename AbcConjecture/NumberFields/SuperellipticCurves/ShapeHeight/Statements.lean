module
public import AbcConjecture.NumberFields.SuperellipticCurves.ShapeHeight.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.CurveCount.Frame
open Polynomial NumberField Height Module

def HeightControl : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Monic → f.natDegree = M → f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, shapeHeight f ≤ η →
    pointHeight f 0 ≤ η → pointHeight f 1 ≤ η →
      (∀ i, logHeight₁ (f.coeff i) ≤ A * (finrank ℚ F + η)) ∧
        ∀ t : F, f.eval t ≠ 0 → logHeight₁ t ≤ A * (finrank ℚ F + η + pointHeight f t)

end AbcNumberFields.CurveCount.Frame
