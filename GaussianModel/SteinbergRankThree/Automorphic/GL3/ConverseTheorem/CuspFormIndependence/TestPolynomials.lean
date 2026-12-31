import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.CuspFormIndependence.ExplicitFormula

noncomputable section
namespace AutomorphicGLn.Converse.Dual
open Complex Set MeasureTheory Filter Polynomial

variable {φ : ℂ[X]} {a b r y Y : ℝ} {z : ℂ} {l : ℕ}

def ends (a b : ℝ) : ℂ[X] := (X - C (a : ℂ)) * (X - C (b : ℂ))

def mass (a b : ℝ) (φ : ℂ[X]) : ℝ := ∫ y in a..b, ‖φ.eval (y : ℂ)‖

end AutomorphicGLn.Converse.Dual
