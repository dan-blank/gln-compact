import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements
import AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots

def Good (l : ℕ) [Fact l.Prime] (io : EllAdicAlgClosure l →+* ℂ) (v : Valuation (EllAdicAlgClosure l) NNReal) (q : ℕ)
    (mu : EllAdicAlgClosure l) : Prop :=
  ‖io mu‖ ^ 2 = (q : ℝ) ^ 2 ∨ (‖io mu‖ ^ 2 = (q : ℝ) ∧ v mu < 1)

end FiniteSupportSections
end G
end PadicSections
