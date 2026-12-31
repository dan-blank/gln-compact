import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def PlacesOverConjugate : Prop :=
  ∀ (K : Type) [Field K] (w w' : ValuationSubring (HE.Cl K)), HE.below w = HE.below w' →
    ∃ g : HE.GK K, HE.act g w = w'

def ResidueFieldCardOverPlace : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (x : B.HPlace ka K) (w : ValuationSubring (HE.Cl K)), HE.below w = x.1 →
    FunctionFieldLFunctionRoots.qw w = Nat.card ka ^ x.deg

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
