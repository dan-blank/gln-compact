import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.ConstantField
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelBijection
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ThreePointRigidity

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroSpecialisation

open B HR

variable {K : Type} [Field K]

abbrev ClosureResidueField (u : ValuationSubring (HE.Cl K)) : Type := IsLocalRing.ResidueField u

def res (u : ValuationSubring (HE.Cl K)) (c : HE.Cl K) (h : c ∈ u) : ClosureResidueField u :=
  IsLocalRing.residue u ⟨c, h⟩

open Classical in
def resOr (u : ValuationSubring (HE.Cl K)) (c : HE.Cl K) : ClosureResidueField u :=
  if h : c ∈ u then res u c h else 0

end GenusZeroSpecialisation

open GenusZeroSpecialisation HR

end G
end PadicSections
