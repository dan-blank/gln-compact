import Reciprocity.FontaineMazur.Traces.Readings.Order

open Finset Real Filter NumberField FontaineMazurTheory.Traces

namespace FontaineMazurTheory.DeRham.Integral

variable {E K : Type} [Field E] [NumberField E] [Field K]

def IsFraction (ι : E →+* K) (a : K) (h : ℝ) : Prop :=
  ∃ (d : ℕ) (b : 𝓞 E), 0 < d ∧ d * a = ι b ∧ d ≤ exp h ∧ house (b : E) ≤ exp h

def CommonDenominators (ι : E →+* K) (t : ℕ → K) (a c : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ (D : ℕ) (d : ℕ → ℕ), 0 < D ∧ log D ≤ x ^ a ∧
    (∀ p ∈ window x (exp x), 0 < d p ∧ ∃ b : 𝓞 E, D * d p * t p = ι b) ∧
    ∑ p ∈ window x (exp x), log p / p * log (d p) ≤ x * x ^ (a - c)

def HasTrivial (R : Rep) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (τ : R.Γ →* Matrix ι ι ℤ_[R.ℓ]) (k : ℕ), 0 < k ∧
    ∀ g, R.tr g = (τ g).trace + k

end FontaineMazurTheory.DeRham.Integral
