import Mathlib
import GaussianModel.Ramanujan.Statement

noncomputable section
namespace FormsOfAllRanks.Statement
open NumberField IsDedekindDomain MeasureTheory RamanujanBound.Statement
open scoped AdeleRing SchwartzMap

structure Eigenform (n : ℕ) (E : Type) [Field E] [NumberField E] where
  φ : GL (Fin n) 𝔸[E] → ℂ
  S : Finset (HeightOneSpectrum (𝓞 E))
  α : HeightOneSpectrum (𝓞 E) → Fin n → ℂ
  cusp : IsCuspForm φ
  satake : ∀ p ∉ S, HasSatake p φ (α p)

variable {n : ℕ} {E : Type} [Field E] [NumberField E]

def Eigenform.factor (f : Eigenform n E) (s : ℂ) (p : {p // p ∉ f.S}) : ℂ := ∏ i, (1 - f.α p i / (p.1.asIdeal.absNorm : ℂ) ^ s)⁻¹

def RiemannHypothesis : Prop := ∀ (E : Type) [Field E] [NumberField E], ∀ n ≥ 2, ∀ f : Eigenform n E,
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → HasProd (f.factor s) (L s)) ∧ ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0

def RankOne : Prop := ∀ (E : Type) [Field E] [NumberField E] (f : Eigenform 1 E), ∃ (L : ℂ → ℂ) (k : ℕ) (τ : ℝ), k ≤ 1 ∧ Differentiable ℂ L ∧
  (∀ s : ℂ, 1 < s.re → HasProd (f.factor s) (L s / (s - τ * .I - 1) ^ k)) ∧ ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0

def EigenformsExist : Prop := ∀ (E : Type) [Field E] [NumberField E] (n), Nonempty (Eigenform n E)

end FormsOfAllRanks.Statement
