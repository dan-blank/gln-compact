import Mathlib
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs
import AnabelianGeometry.Foundations.LFunctions.Poles.Pole

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

open B CurveTraceFormula GeometricTowerFields FunctionFieldLFunctionRoots

def ExistsFrobeniusLift : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∃ ph0 : HE.GK K, ∀ c : kk p K, ph0 (c : HE.Cl K) = (c : HE.Cl K) ^ Nat.card ka

end G
end PadicSections
