import ZilberPink.Shimura.Reduction
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Shimura.HermitianDomains.KillingForm

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink
open Matrix Complex MvPolynomial
open SiegelZilberPink (Par Lev RkLe ent ex)
namespace SubvarietyGenericStructure
open ShimuraZilberPink.L
variable {n : ℕ} {D : LieLatticeDatum} {U U' : RationalSubspace₃ D.n} {x y : CoordVector D.n ℝ} {γ : IntegralGL₃ D.n}

theorem intCast_mulVec₂ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : CoordVector n ℤ) : cz (A *ᵥ a) = A.map (Int.cast : ℤ → ℚ) *ᵥ cz a := by
  funext i; simp [cz, mulVec, dotProduct]
end SubvarietyGenericStructure

end ShimuraZilberPink
