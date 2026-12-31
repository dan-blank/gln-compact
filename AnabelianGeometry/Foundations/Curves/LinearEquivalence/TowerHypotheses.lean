import Mathlib
import AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.OrdinarityOverConstants
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

def DivisorOfPower : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (f : F) (D : HDiv k F) (n : ℕ),
    IsDivOf k F f D → IsDivOf k F (f ^ n) ((n : ℤ) • D)

end G
end PadicSections

end
