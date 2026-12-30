module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Fibre
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Statement
public import AbcConjecture.NumberFields.Vojta.Effective.FrameInequality.Statement
public import AbcConjecture.NumberFields.Chevalley.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcVojtaHyperbolicity NumberField Height MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities AbcNumberFields.V.Charts
open Fintype (card)

variable (E : ℕ → ℕ)

def GradientBound : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  Bounded g Φ → ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + E g

def QuotientsDefined (e : ℕ) (P : Pair) {F : Type} [Field F] (z : Point P.K F) : Prop :=
  ∀ f, QuotOfSize e P.x f → f ∈ z.A

variable (a : ℕ) (G : ℕ → ℕ)

end AbcNumberFields.V.Four
