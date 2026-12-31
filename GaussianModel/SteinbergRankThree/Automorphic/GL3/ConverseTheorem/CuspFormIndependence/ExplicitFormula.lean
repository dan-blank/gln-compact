import Mathlib

noncomputable section
namespace AutomorphicGLn.Converse.Dual
open Complex Set MeasureTheory Filter Topology
open scoped FourierTransform Real

def lap (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ y : ℝ, f y * exp (z * y)

variable {f : ℝ → ℂ} {ε η T B E : ℝ}

def Pairs (f : ℝ → ℂ) (ε : ℝ) (G : ℂ → ℂ) (r : ℂ) : Prop :=
  Integrable (fun t : ℝ => lap f (ε + t * I) * G (ε + t * I)) ∧ ∫ t : ℝ, lap f (ε + t * I) * G (ε + t * I) = 2 * π * r

end AutomorphicGLn.Converse.Dual
