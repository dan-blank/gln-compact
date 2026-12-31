import ZilberPink.Siegel.PointCounting.IdempotentFiltration

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.Count
open Matrix Filter Topology IdempotentFiltration

variable {g : ℕ}

def Disc (Q : (I8 g → ℂ) → Matrix (Fin g) (Fin g) ℂ → Prop) (d₀ : I8 g → ℤ)
    (p : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ (τ : ℂ → Matrix (Fin g) (Fin g) ℂ) (d : ℂ → I8 g → ℂ),
    (∀ a b, DifferentiableOn ℂ (fun t => τ t a b) (Metric.ball 0 1)) ∧
    (∀ e, DifferentiableOn ℂ (fun t => d t e) (Metric.ball 0 1)) ∧ τ 0 = p ∧
    d 0 = (fun e => (d₀ e : ℂ)) ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0) ∧
    (∀ e e', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, MvPolynomial.eval ![d t e, d t e'] H = 0) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (τ t).IsSymm ∧ ((τ t).map Complex.im).PosDef ∧ Q (d t) (τ t)

end SiegelZilberPink.Count
