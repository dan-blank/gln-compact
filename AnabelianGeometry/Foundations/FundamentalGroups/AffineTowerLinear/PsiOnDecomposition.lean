import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs

noncomputable section

namespace PadicSections
namespace G
namespace DecompositionPsiAdditivity

open PsiSemilinearData

section Gen

variable {A : Type} [CommRing A] {q : ℕ} [NeZero q]

theorem psi_add (D : Dat A q) (a a' : A) : psi D (a + a') = psi D a + psi D a' :=
  (SemilinearSection.semi_holds A q D a a' 0).1

end Gen

variable {k0 : Type} [Field k0] {q : ℕ} [NeZero q]

end DecompositionPsiAdditivity
end G
end PadicSections
