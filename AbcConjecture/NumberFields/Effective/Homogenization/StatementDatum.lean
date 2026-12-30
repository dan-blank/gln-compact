import AbcConjecture.NumberFields.Effective.Homogenization.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial

def HShape : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (Tw' ι φ s) ≤ kH k ∧ Fintype.card (Rl' κ φ s) ≤ kH k ∧ Fintype.card φ ≤ kH k ∧ n ≤ kH k ∧ s ≤ kH k ∧
    k < kH k ∧ 1 ≤ k

def HomogenisedDatumHypotheses : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Qc : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), 0 < J → BlockC.CalcHyp s k Qc J z ρ u g τ γ → M ≠ 0 → lp M ≤ k * J →
  (∀ l, 0 ≤ tau' (s := s) n k τ u l ∧ tau' (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, (∀ f, g j f ≤ kH k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      lp (eval z (u j f)) ≤ (scH k * J) / 4) ∧
    Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ gam' k γ j ∧
    gam' k γ j + 1 / (kH k : ℝ) ≤ ∑ f, g j f * (lp (eval z (u j f)) / (scH k * J))) ∧
  M' s z u M ≠ 0 ∧ lp (M' s z u M) ≤ (kH k : ℝ) * (scH k * J)

end AbcNumberFields.E.Homog
