import Mathlib
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.InvariantDivisors

noncomputable section

namespace PadicSections
namespace G
namespace TwistBijection

open B V Function FiniteOrbitPeriodicity ResidueTwist TwistRelation

variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] (X : FrobeniusTwistData₂ kb F)

attribute [local instance] Classical.propDecidable

def psiOf (N : ℤ) (D0 : HDiv kb F) : kb → F :=
  if h : D0 ∈ InvariantEffectiveDivisors X N ∧ 2 * (X.g : ℤ) - 2 < HDiv.deg D0 - X.T.card then
    Classical.choose (OrbitInterpolation.psi_exists X D0 h.1.2.1 h.1.2.2.1 h.2)
  else fun _ => 0

def la : kb := Classical.choose (FiniteFieldGeneratorNonzeroTrace.exists_generator_norm_exact_order X.Q X.hQ2 X.hQ0 X.d X.d_pos)

def fE (N : ℤ) (Δ : HDiv kb F) : F :=
  if h : Δ ∈ InvariantEffectiveDivisors X N then Classical.choose (invariantDivisorRep_rel X h) else 1

def tau (N : ℤ) (Δ : HDiv kb F) : HDiv kb F :=
  invariantDivisorRep X N Δ + divOf (kb := kb) (OrbitValueTwist X (psiOf X N (invariantDivisorRep X N Δ)) (la X) (fE X N Δ))

variable {X}
variable {N : ℤ} (hN : 2 * (X.g : ℤ) - 2 + X.T.card < N)
include hN

end TwistBijection
end G
end PadicSections
