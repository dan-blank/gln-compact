import Mathlib
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
import Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplicationModularity
open NumberField
noncomputable section
namespace TotallyRealModularity
def SerreCMCriterion : Prop := ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
  IsOfCMType W → EllipticTateModule.HasComplexMultiplication₂ W
end TotallyRealModularity
