import AbcConjecture.NumberFields.AllDegrees.BinaryForms
import AbcConjecture.NumberFields.BinaryForm.NumberField.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open NumberField Module MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcFoundations.WittJets.PrimeClasses (ex)

def coverLog (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * coverRadius F)

def LogNormLaws : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ logNorm x ∧ logNorm x ≤ lh x ∧ logNorm (x * y) = logNorm x + logNorm y ∧
  (∀ k : ℕ, logNorm (x ^ k) = k * logNorm x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm x

def ShiftLeError : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ formError q r F H

def BalancedPoint : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, coverRadius F * Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * coverRadius F * Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * coverLog F

def NearUnitBalanced : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ lh s₀ ≤ 2 * coverLog F ∧
    r * lh β ≤ lh y - logNorm y + r * coverLog F ∧ lh (y * ζ ^ r) ≤ logNorm y + 2 * r * coverLog F

def PartsBalanced : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y = (∏ j, u j ^ ex r j) * y' ∧
    lh n₀ ≤ (r ^ 4 + 1) * coverLog F ∧ lh y' ≤ lh y + (r ^ 4 + 1) * coverLog F ∧
    (∀ j, lh (u j) ≤ logNorm y + coverLog F) ∧ lh (∏ j, u j ^ (ex r j - 1)) ≤ logNorm y + r ^ 4 * coverLog F ∧
    (1 - 2 / (r : ℝ)) * logNorm y - AbcNumberFields.F.logRad (Ideal.span {y}) / finrank ℚ F ≤
      logNorm (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def NearUnitSplit : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β = s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    lh ζ' ≤ lh φ + coverLog F ∧ lh ρ' ≤ lh β + lh s₀ + coverLog F

def SmallBezout : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * coverLog F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ lh M ≤ 2 * coverLog F ∧ lh t' ≤ lh x + coverLog F ∧
    lh s' ≤ lh y + 3 * coverLog F

end AbcNumberFields.DegreeFree.Form.Data
