import ZilberPink.Siegel.SiegelMethodStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def ThetaNullSizeBound : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∃ c C : ℝ, 0 < c ∧ ∀ τ ∈ siegel g, ∀ T ∈ 𝒯, ∀ Y : ℝ, 0 ≤ Y →
  Real.exp (-Y) * ‖thetaNull₂ M τ‖ ^ 4 ^ g ≤ ‖chi M T τ‖ → ∃ γ : Sp g, Reduced c (act γ.1 τ) ∧
    trIm (act γ.1 τ) ≤ C * (1 + Y) ∧ ∀ i j, |cx (act γ.1 τ) i j| ≤ C * (1 + Y)
end SiegelZilberPink
