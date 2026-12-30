module
public import AbcConjecture.NumberFields.SuperellipticCurves.ShapeHeight.Heights.Statements.Roots

@[expose] public section

noncomputable section
namespace AbcNumberFields.CurveCount.Frame.Heights
open Polynomial NumberField Height Module AbcNumberFields.CurveCount.Frame

namespace HeightControlOf

theorem logHeight₁_algebraMap (hB : LogHeightBaseChange) (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← hB F L ![x, 1]]
  congr 1
  funext i
  fin_cases i <;> simp

end HeightControlOf

end AbcNumberFields.CurveCount.Frame.Heights
