import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace AddL

open Polynomial

instance addLNeZeroCard (k0 : Type) [Field k0] [Finite k0] : NeZero (Nat.card k0) :=
  ⟨Nat.card_pos.ne'⟩

end AddL
end G
end PadicSections
