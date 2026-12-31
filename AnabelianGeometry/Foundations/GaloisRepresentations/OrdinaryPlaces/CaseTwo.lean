import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements
import AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.EllAdicLemmas
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.MobiusCoordinateStatement

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def ComapPlaceNeTop : Prop :=
  ∀ (K C : Type) [Field K] [Field C] [Algebra K C] [Algebra.IsAlgebraic K C]
    (w : ValuationSubring (HE.Cl C)), w ≠ ⊤ → w.comap (algebraMap K (HE.Cl C)) ≠ ⊤

end FunctionFieldLFunctionRoots
end G
end PadicSections
