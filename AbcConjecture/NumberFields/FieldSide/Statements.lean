import AbcConjecture.NumberFields.Foundations.NumberFieldDefs

noncomputable section
namespace AbcNumberFields.F
open NumberField Module AbcNumberFields.UniformInequality
open AbcFoundations.WittJets.PrimeClasses (ex)

def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def logRad {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def psi {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2
def complexPsi (z : ℂ) : ℂ := 4 * z / (1 + z) ^ 2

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

def Representative : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F) (B : ℝ), 0 ≤ B →
  (∀ w : InfinitePlace F, w X ≤ Real.exp B) → ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧
    lh c ≤ AbcVojtaHyperbolicity.ht X + lD F ∧ lh a ≤ AbcVojtaHyperbolicity.ht X + lD F + B ∧ lh (c - a) ≤ AbcVojtaHyperbolicity.ht X + lD F + B + 1 ∧
    finrank ℚ F * (AbcVojtaHyperbolicity.ht X - B) ≤ logNorm c ∧ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * lD F

def RadicalBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), a ≠ 0 → c ≠ 0 → c - a ≠ 0 →
  logRad (Ideal.span {a}) + logRad (Ideal.span {c - a}) + logRad (Ideal.span {c}) ≤
    finrank ℚ F * AbcVojtaHyperbolicity.normalizedLogRadical ((a : F) / c) + 3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ)

def Bezout : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
    Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) + bezoutConst (finrank ℚ F) * lD F ∧
    lh s ≤ finrank ℚ F * lh c + bezoutConst (finrank ℚ F) * lD F

def HeightLaws : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcVojtaHyperbolicity.ht (y + 1) ≤ AbcVojtaHyperbolicity.ht y + Real.log 2 ∧ AbcVojtaHyperbolicity.ht (2 * y) ≤ AbcVojtaHyperbolicity.ht y + Real.log 2 ∧
  AbcVojtaHyperbolicity.ht y⁻¹ = AbcVojtaHyperbolicity.ht y ∧ AbcVojtaHyperbolicity.ht (y ^ 2) = 2 * AbcVojtaHyperbolicity.ht y ∧ AbcVojtaHyperbolicity.ht (-y) = AbcVojtaHyperbolicity.ht y

def PsiHeight : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ -1 →
  2 * AbcVojtaHyperbolicity.ht X - 5 ≤ AbcVojtaHyperbolicity.ht (psi X) ∧ AbcVojtaHyperbolicity.ht (psi X) ≤ 2 * AbcVojtaHyperbolicity.ht X + 5

def PsiRadical : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ 0 → X ≠ 1 → X ≠ -1 →
  AbcVojtaHyperbolicity.normalizedLogRadical (psi X) ≤ AbcVojtaHyperbolicity.normalizedLogRadical X + AbcVojtaHyperbolicity.ht X + 2

def PsiComplex : Prop := ∀ (d : ℕ) (z : ℂ) (i j : ℕ), i < j → j ≤ i + d → (2 : ℝ) * 16 ^ d < ‖complexPsi^[i] z‖ →
  ‖complexPsi^[j] z‖ ≤ (2 : ℝ) * 16 ^ d

def Bounded : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
  AbcVojtaHyperbolicity.normalizedLogRadical x ≤ (1 - δ) * AbcVojtaHyperbolicity.ht x → 5 ≤ AbcVojtaHyperbolicity.ht x →
  ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
    AbcVojtaHyperbolicity.ht x ≤ AbcVojtaHyperbolicity.ht X ∧
    δ / 2 ^ (finrank ℚ F + 2) * AbcVojtaHyperbolicity.ht X - (7 * finrank ℚ F + 5) ≤ AbcVojtaHyperbolicity.ht X - AbcVojtaHyperbolicity.normalizedLogRadical X

end AbcNumberFields.F
