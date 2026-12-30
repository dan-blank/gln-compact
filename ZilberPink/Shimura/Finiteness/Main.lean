import ZilberPink.Shimura.Finiteness.GroupAction
import ZilberPink.Shimura.Analysis.Statements
import ZilberPink.AbelianType.PoincareSeries.Numerator

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink
open Matrix Complex MvPolynomial
open SiegelZilberPink (Par Lev RkLe ent ex)
namespace SubvarietyGenericStructure
open ShimuraZilberPink.L
variable {n : ℕ} {D : LieLatticeDatum} {U : RationalSubspace₃ D.n} {x y : CoordVector D.n ℝ}

def zr (a : CoordVector n ℤ) : CoordVector n ℝ := cq (cz a)
end SubvarietyGenericStructure

end ShimuraZilberPink
