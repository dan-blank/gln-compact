import ZilberPink.AbelianType.PoincareSeries.Numerator
import ZilberPink.Shimura.Transport.Iface
import ZilberPink.Siegel.AlgebraicityStatements
import ZilberPink.MumfordTateComplexity.DescentStatements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.GaloisOrbits
open Matrix Complex MvPolynomial ShimuraZilberPink.LieLatticeDatum
open SiegelZilberPink (Par)
open SiegelZilberPink.F (fm img)
open ShimuraZilberPink.As (Cht)

def Spn {n : ℕ} (U : RationalSubspace₃ n) (X : ℕ) : Prop := U ≤ Submodule.span ℚ {x ∈ U | ∃ a, x = cz a ∧ ∀ i, |a i| ≤ X}
end ShimuraZilberPink.GaloisOrbits
