import ZilberPink.Shimura.Reduction
import ZilberPink.Siegel.ModularFormStatements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink
open Matrix Complex MvPolynomial
open SiegelZilberPink (Par Lev RkLe ent ex)
open LieLatticeDatum

def qr {n n' : ℕ} (α : Matrix (Fin n') (Fin n) ℚ) : Matrix (Fin n') (Fin n) ℝ := α.map (Rat.cast : ℚ → ℝ)
namespace LieLatticeDatum
variable (D : LieLatticeDatum)
def cen (U : RationalSubspace₃ D.n) : RationalSubspace₃ D.n := ⨅ x ∈ U, LinearMap.ker (ad D.L ℚ x).mulVecLin
def der (U : RationalSubspace₃ D.n) : RationalSubspace₃ D.n := Submodule.span ℚ {z | ∃ x ∈ U, ∃ x' ∈ U, z = ad D.L ℚ x *ᵥ x'}
def IsProj (U : RationalSubspace₃ D.n) (N : ℕ) (v : SquareMatrix₁₁ D.n ℤ) : Prop := 0 < N ∧ ∀ a, cz (v *ᵥ a) ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • cz a - cz (v *ᵥ a)) ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ x = 0
variable {D} (C : D.Canon)
end LieLatticeDatum

end ShimuraZilberPink
