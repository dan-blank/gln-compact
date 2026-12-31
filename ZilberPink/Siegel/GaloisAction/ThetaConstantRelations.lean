import ZilberPink.Siegel.GaloisAction.MarkingsIsogenyKey
import ZilberPink.Siegel.GaloisAction.ThetaSeries
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaGaloisAction
open Matrix Complex MvPolynomial
variable {g : ℕ} {N : ℕ} {σ : ℂ ≃+* ℂ}

def dg (g : ℕ) (k : ℤ) : Mat g ℤ := fromBlocks (k • 1) 0 0 1
theorem diagonalTwist_one : dg g 1 = 1 := by simp [dg]
end SiegelZilberPink.ThetaGaloisAction
