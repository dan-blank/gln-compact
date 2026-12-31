import AbelianVarieties.MumfordTate.TateForms.Analysis.PuncturedPlane.TaylorBounds
import AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Matrix Topology Filter Complex
open UpperHalfPlane hiding I
open PowerSeries hiding exp sin cos
open scoped MatrixGroups Real
noncomputable section
namespace MumfordTateTateForms.Q.Le
open MumfordTateTateForms.V (UniversalCover₂)
variable {K : IntermediateField ℚ ℂ} {n : ℕ}

def Rad (p : ℂ⟦X⟧) : Prop := ∀ t : ℂ, ‖t‖ < 1 → Summable fun j => coeff j p * t ^ j
def HasExponentialExpansion (lq : ℂ → ℂ) (N : ℕ) (h : ℂ → ℂ) (p : ℂ⟦X⟧) : Prop := Rad p ∧ ∀ w, 0 < w.im → At p (exp (lq w / N)) (h w)
abbrev zs (p : ℤ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.map (Int.castRingHom ℂ) p
def th2 (τ : ℂ) : ℂ := exp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ
def th3 (τ : ℂ) : ℂ := jacobiTheta₂ 0 τ
def thetaFour (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ
def tA (τ : ℂ) : ℂ := th2 τ ^ 4
def tB (τ : ℂ) : ℂ := thetaFour τ ^ 4
def tC (τ : ℂ) : ℂ := th3 τ ^ 4
def f0 (τ : ℂ) : ℂ := th3 τ ^ 2
def LambdaComplexDomain : Set ℂ := {τ | 0 < τ.im}
def HasQExpansion₂ (N : ℕ) (F : ℂ → ℂ) (p : ℂ⟦X⟧) : Prop := HasExponentialExpansion (fun τ => π * I * τ) N F p
end MumfordTateTateForms.Q.Le
