import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Constructible.FiniteProjection
import AbelianVarieties.ThetaFunctions.Chow.Connectedness

namespace Abc.Constructible

open MvPolynomial Filter Topology
section

variable {ι : Type}

section
variable {E : Type} [NormedAddCommGroup E] {f g : E → ℝ}

def HasPolynomialGrowth (f : E → ℝ) : Prop :=
  ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ e

theorem HasPolynomialGrowth.mul (h : HasPolynomialGrowth f) (h' : HasPolynomialGrowth g) :
    HasPolynomialGrowth fun x => f x * g x := by
  obtain ⟨C, e, h1, h2⟩ := h
  obtain ⟨C', e', h3, h4⟩ := h'
  refine ⟨C * C', e + e', by positivity, fun x => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h2 x) (h4 x) (abs_nonneg _) (by positivity)

end

variable [Fintype ι]

variable {Q : Polynomial (MvPolynomial ι ℂ)} {D : MvPolynomial ι ℂ}

end

theorem isPreconnected_zeros_of_irreducible_monic {κ : Type} [Fintype κ]
    {Q : Polynomial (MvPolynomial κ ℂ)} (hm : Q.Monic)
    (hi : Irreducible Q) {D : MvPolynomial κ ℂ}
    (hs : ∀ y, eval y D ≠ 0 → (Q.map (eval y)).Separable) :
    IsPreconnected {x : (κ → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} := by
  intros; apply _root_.AnalyticThetaSeries.K.mono_conn <;> assumption

end Abc.Constructible
