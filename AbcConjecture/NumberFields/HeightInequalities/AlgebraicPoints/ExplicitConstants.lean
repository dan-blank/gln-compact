import AbcConjecture.NumberFields.AllDegrees.Vojta.RationalFunctions

noncomputable section
namespace AbcNumberFields.Extra.AllPoints
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.SharpDiscriminant.Rat UniformInequality AbcNumberFields.DegreeFree
  AbcNumberFields.DegreeFree.Vojta
open AbcVojtaHyperbolicity (ht)
open AbcNumberFields.V.Rational (Killable)

def ShortMultiplesWith : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ],
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, lh (y i) ≤ Y) →
    L + Y + 20 * (Fintype.card μ + 1) * fieldError F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, lh (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      lh (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + 20 * (Fintype.card μ + 1) * fieldError F ∧
      lh (t b) ≤ 2 * Real.log w ∧ lh (v b i) ≤ 2 * Real.log w

def mergeConstant (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ) : ℕ :=
  ⌈100 * (A + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)⌉₊

def MergeWith : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ),
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), fieldError F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ lh (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ lh (w f s i) ≤ ν) ∧
      (∀ f, lh (y f) ≤ ν' ∧ lh (g f) ≤ mergeConstant ζ φ A C * J) ∧ ν ≤ mergeConstant ζ φ A C * J ∧
      ν' ≤ mergeConstant ζ φ A C * J ∧ U ≠ 0 ∧ lh U ≤ mergeConstant ζ φ A C * J ∧ M ≠ 0 ∧
      lh M ≤ mergeConstant ζ φ A C * fieldError F ∧ lh μ ≤ mergeConstant ζ φ A C * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + orderSum β a b / finrank ℚ F ≤ logNorm U + mergeConstant ζ φ A C * fieldError F

def ShortMultiplesWithOf : Prop := SmallDifferent → SmallRemainder → ShortMultiplesWith
def MergeWithOf : Prop := Denominators → DominantSum → CommonPlace → MergeWith

end AbcNumberFields.Extra.AllPoints
