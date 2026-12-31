import Mathlib
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.PeriodicPointValues

noncomputable section

namespace PadicSections
namespace G
namespace ResidueTwist

open B V Function FiniteOrbitPeriodicity

variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] (X : FrobeniusTwistData₂ kb F)

def Good (D0 : HDiv kb F) (f : F) : Prop :=
  f ≠ 0 ∧ X.s.σ f = f ∧ InL D0 f ∧ ∀ W ∈ X.T, W.1.valuation f = 1

def OrbitValueTwist (ψ : kb → F) (μ : kb) (f : F) : F := f + ψ ((μ - 1) * ConstantBaseChange.residueValue X.W0 f)

variable {X}
variable {D0 : HDiv kb F} {ψ : kb → F}

end ResidueTwist
end G
end PadicSections
