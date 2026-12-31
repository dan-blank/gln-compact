import GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.Smoothing
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.Projection

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity Newton Tail Finset
open True.ResonantSeries (Scheme PartialSumsConverge DecaysGeometrically)
open scoped Polynomial

variable {n k : ℕ} {κ : Type} {Q : ℂ[X][X]} {t δ : ℝ}

def rest (G : FormOperator n) : FormOperator n := d₁ * G * d₂ + (G * d₂ - d₂ * G) * d₁

namespace ProjectedNewtonOperators

variable (N : ProjectedNewtonOperators n Q) (π : SmoothingParameters) (j : ℕ)

def G : FormOperator n := N.K + homotopy 1 π.weak * N.P 1 + ∑ i ∈ range j, (π.Psi (2 * 2 ^ i) * N.S (2 ^ i) + π.bridge (2 ^ i) * N.P (2 ^ i))

def inc (R : ℝ) : FormOperator n := rest (π.Psi (2 * R) * N.S R + π.bridge R * N.P R)

end ProjectedNewtonOperators

end FormsAsCovers.Summit.Tempered.Series
