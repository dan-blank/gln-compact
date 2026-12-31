import ZilberPink.ShimuraEffective.Statement
import ZilberPink.Shimura.CanonicalModels.Statements
import ZilberPink.SiegelEffective.UniformBounds.ConeIdealTree
import ZilberPink.UniversalFamily.ArithmeticHypotheses.Part01
import ZilberPink.ShimuraEffective.SizeBounds.SizeCalculus
import ZilberPink.Shimura.GaloisOrbits.RationalSubspaceSize
import ZilberPink.SiegelEffective.EffectiveComplexity.RationalMatrixSpaces

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.GaloisOrbits.RationalSubspaceSize
open Matrix ShimuraZilberPink.L ShimuraZilberPink.LieLatticeDatum
open MumfordTateComplexity (zq)
open ShimuraEffective (A Big)
variable {n R c : ℕ}

def CutToSpanSizeExponent (n c : ℕ) : Prop := ∀ (W : RationalSubspace₃ n) X, Cut W X → Spn W ((X + 2) ^ c)
variable {D : LieLatticeDatum} (s : ShimuraEffective.Small D.L R)
include s
end ShimuraZilberPink.GaloisOrbits.RationalSubspaceSize
