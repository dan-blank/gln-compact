module
public import AbcConjecture.NumberFields.SuperellipticCurves.ShapeHeight.Heights.Statements.Places

@[expose] public section

noncomputable section
namespace AbcNumberFields.CurveCount.Frame.Heights
open Polynomial NumberField Height Module AbcNumberFields.CurveCount.Frame

def CoeffHeight : Prop := ∀ (L : Type) [Field L] [NumberField L] {M : ℕ} (e : Fin M → L) (i : ℕ),
  logHeight₁ ((∏ j, (X - C (e j))).coeff i) ≤ ∑ j, logHeight₁ (e j) + M * finrank ℚ L * Real.log 2

def SplitsExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), f.Monic → f.Separable →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e : Fin f.natDegree → L),
    Function.Injective e ∧ f.map (algebraMap F L) = ∏ j, (X - C (e j))

end AbcNumberFields.CurveCount.Frame.Heights
