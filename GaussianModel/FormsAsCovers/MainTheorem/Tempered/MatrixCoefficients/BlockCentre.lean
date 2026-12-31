import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.SmallOperators
import Mathlib.RingTheory.AdjoinRoot

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity.Capelli (Weights HasGLCommutators capAt HasParameters less less_apply rooted)
open Polynomial

variable {n k J : ℕ} {σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ}

def top : Fin 2 → Fin (k + 2) := ![0, 1]

section
variable {R : Type*} [Ring R] [Algebra ℂ R]

variable {L : Matrix (Fin (k + 2)) (Fin (k + 2)) R}

def Quadratic (z y : R) : Prop := ∃ α β : ℂ, ∀ w, z * (z * (y * w)) + y * (z * (z * w)) = 2 • (z * (y * (z * w))) + α • (z * (y * w) + y * (z * w)) + β • (y * w)

end

variable (k) in
def levi : Subalgebra ℂ (Module.End ℂ (Weights (k + 2))) := Algebra.adjoin ℂ {D | ∃ e a b, rightF e (top a) (top b) = D}

variable {A : Type*} [CommRing A] [Algebra ℂ A] {ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))} {t d : Bool → A} {z : A}

end FormsAsCovers.Summit.Tempered.Coef
