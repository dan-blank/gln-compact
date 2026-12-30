import ZilberPink.Shimura.Reduction
import ZilberPink.Siegel.PointCounting.Statement

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.N
open Matrix Complex Filter Topology ShimuraZilberPink.LieLatticeDatum
variable (D : LieLatticeDatum)

def br (R : Type) [CommRing R] (x x' : CoordVector D.n R) : CoordVector D.n R := ad D.L R x *ᵥ x'
def Aut {R : Type} [CommRing R] (g : SquareMatrix₁₁ D.n R) : Prop := IsUnit g.det ∧ ∀ x, g * ad D.L R x = ad D.L R (g *ᵥ x) * g
def top {D : LieLatticeDatum} (f : ℤ →₀ CoordVector D.n ℝ) (b : ℤ) : CoordVector D.n ℝ := f.sum fun c x => if b ≤ c then (-2 : ℝ) • x else 0
end ShimuraZilberPink.N
