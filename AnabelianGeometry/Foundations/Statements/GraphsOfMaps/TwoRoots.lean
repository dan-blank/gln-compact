import AnabelianGeometry.Foundations.Statements.GraphsOfMaps.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.AdmissibleSubgroups
import AnabelianGeometry.Foundations.Statements.Places.Basic

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def IsTowerLayer₃ {K : Type} [Field K] (p l : ℕ) (Y Y' : Cv K) (a' : ℕ) : Prop := Y'.IsAdmissibleCurve p a' ∧ Y.F ≤ Y'.F ∧
  (∀ w : ValuationSubring (HE.Cl K), Gd Y'.F Y'.S w ↔ Gd Y.F Y.S w) ∧ GeometricProLKernelSet p l Y' = GeometricProLKernelSet p l Y
end AffineCurveCorrespondences
end G
end PadicSections
