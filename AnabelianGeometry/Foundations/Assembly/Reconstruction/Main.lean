import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p l : ℕ) (D : Datum K)

def algebraicConstants : Set D.Om := {x | ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}

def KummerClassVanishes (m : ℕ) (x : D.Om) : Prop :=
  ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, InKummerKernel p l D m x g

end HE

end G
end PadicSections
