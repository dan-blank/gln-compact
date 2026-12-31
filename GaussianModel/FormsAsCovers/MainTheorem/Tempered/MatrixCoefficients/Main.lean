import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.LeadingTerm
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Integrality

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity.Capelli (Weights)
open Real
open Complex (I)
open Polynomial (aeval_algHom_apply)

variable {k K : ℕ} {σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {A : Type*} [CommRing A] [Algebra ℂ A] {ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))} {t d : Bool → A} {z : A}

variable (t d z) in
def named : Subalgebra ℂ A := Algebra.adjoin ℂ {a | a = z ∨ ∃ e, a = t e ∨ a = d e}

variable (h : ActsAsBlockOperators ρ t d z)
include h

theorem ActsAsBlockOperators.mem {a} (m : a ∈ named t d z) : ρ a ∈ centre k := Algebra.adjoin_le (S := (centre k).comap ρ) (fun _ m => Algebra.subset_adjoin <| by
  obtain rfl | ⟨e, rfl | rfl⟩ := m; exacts [.inl h.unit, .inr ⟨e, .inl (h.trace e)⟩, .inr ⟨e, .inr (h.det e)⟩]) m

theorem ActsAsBlockOperators.pow : ρ z ^ (k + 2) = 1 := LinearMap.ext fun u => Weights.ext fun g _ => by
  have key z (j : ℕ) (u : Weights (k + 2)) : (scalar z ^ j) u g = u (z.1 ^ j • g) := by
    induction j generalizing u with
    | zero => simp
    | succ j i => rw [pow_succ, Module.End.mul_apply, i, scalar_apply, smul_smul, pow_succ']
  have : (k + 2 : ℂ) ≠ 0 := by norm_cast
  rw [h.unit, stretch_eq, key]; simp [← Complex.exp_nat_mul, mul_div_cancel₀ _ this, Complex.exp_neg]

variable (o : 0 ≤ σ) (lt : σ < 4⁻¹)
include o lt

end FormsAsCovers.Summit.Tempered.Coef
