import Mathlib
import AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

abbrev EllAdicAlgClosure (l : ℕ) [Fact l.Prime] : Type := PadicAlgCl l

def qw {C : Type} [Field C] (w : ValuationSubring (HE.Cl C)) : ℕ :=
  Nat.card (IsLocalRing.ResidueField (HE.below w))

end FunctionFieldLFunctionRoots
end G
end PadicSections
