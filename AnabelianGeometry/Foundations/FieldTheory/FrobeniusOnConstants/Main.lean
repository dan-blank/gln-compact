import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusOnConstants.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FrobSigA

open Polynomial

variable (p : ℕ) [Fact p.Prime]

def fsT : Type := AlgebraicClosure (fsK p)

instance fsT_field : Field (fsT p) := inferInstanceAs (Field (AlgebraicClosure (fsK p)))

instance fsT_ac : IsAlgClosed (fsT p) := inferInstanceAs (IsAlgClosed (AlgebraicClosure (fsK p)))

end FrobSigA
end G
end PadicSections

end
