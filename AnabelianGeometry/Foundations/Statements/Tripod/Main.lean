import AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements
import AnabelianGeometry.Foundations.Valuations.OrderBounds.AtPoint

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

variable {K : Type} [Field K] (p l : ℕ)
variable [Fact p.Prime] [Fact l.Prime] [CharP K p]
def Gd (F : IntermediateField K (HE.Cl K)) (S : Set (ValuationSubring F)) (w : ValuationSubring (HE.Cl K)) : Prop :=
  w ≠ ⊤ ∧ w.comap (algebraMap F (HE.Cl K)) ∉ S
variable (E : Polynomial ℤ) (a : ℕ)
variable {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K))
end AffineCurveCorrespondences
end G
end PadicSections
