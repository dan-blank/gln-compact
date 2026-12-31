import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AddL

open Polynomial

variable {k0 K : Type} [Field k0] [Field K] [Algebra k0 K]

def IsFrobeniusDecompositionBy {q : ℕ} (DU : PsiSemilinearData.Dat K q) (y : K) : Prop :=
  (∀ t, DU.si t = t ^ q) ∧ DU.y = y

end AddL
end G
end PadicSections
