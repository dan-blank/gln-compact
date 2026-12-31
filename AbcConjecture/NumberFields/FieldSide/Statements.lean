import AbcConjecture.NumberFields.Foundations.NumberFieldDefs

noncomputable section
namespace AbcNumberFields.F
open NumberField Module AbcNumberFields.UniformInequality
open AbcFoundations.WittJets.PrimeClasses (ex)

def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def logRad {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def bezoutConst (d : ℕ) : ℕ := 100 * (d + 1) ^ 3
def fieldStageConst (d r : ℕ) : ℕ := 100 * (bezoutConst d + (d + 1) * r ^ 4)

def HouseCalculus : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  lh (x * y) ≤ lh x + lh y ∧ lh (x + y) ≤ max (lh x) (lh y) + 1 ∧ lh (-x) = lh x ∧ 0 ≤ lh x ∧
  (y ≠ 0 → lh x ≤ lh (x * y) + ((finrank ℚ F : ℝ) - 1) * lh y) ∧
  (x ≠ 0 → 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * lh x) ∧ (x ≠ 0 → y ≠ 0 → logNorm (x * y) = logNorm x + logNorm y) ∧
  ∀ n : ℤ, lh (n : 𝓞 F) = lp n ∧ logNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def HeightFraction : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * AbcVojtaHyperbolicity.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    logNorm c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def HeightLaws : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcVojtaHyperbolicity.ht (y + 1) ≤ AbcVojtaHyperbolicity.ht y + Real.log 2 ∧ AbcVojtaHyperbolicity.ht (2 * y) ≤ AbcVojtaHyperbolicity.ht y + Real.log 2 ∧
  AbcVojtaHyperbolicity.ht y⁻¹ = AbcVojtaHyperbolicity.ht y ∧ AbcVojtaHyperbolicity.ht (y ^ 2) = 2 * AbcVojtaHyperbolicity.ht y ∧ AbcVojtaHyperbolicity.ht (-y) = AbcVojtaHyperbolicity.ht y

def Bounded : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
  AbcVojtaHyperbolicity.normalizedLogRadical x ≤ (1 - δ) * AbcVojtaHyperbolicity.ht x → 5 ≤ AbcVojtaHyperbolicity.ht x →
  ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
    AbcVojtaHyperbolicity.ht x ≤ AbcVojtaHyperbolicity.ht X ∧
    δ / 2 ^ (finrank ℚ F + 2) * AbcVojtaHyperbolicity.ht X - (7 * finrank ℚ F + 5) ≤ AbcVojtaHyperbolicity.ht X - AbcVojtaHyperbolicity.normalizedLogRadical X

end AbcNumberFields.F
