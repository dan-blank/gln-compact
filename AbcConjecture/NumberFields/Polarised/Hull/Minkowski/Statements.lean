module
public import AbcConjecture.NumberFields.Consequences.PolarisedMaps.AbsoluteSiegelLemma
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers

@[expose] public section

noncomputable section
namespace AbcNumberFields.Polarised.Hull
open AbcNumberFields.Polarised Module Real NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory Matrix
open scoped nonZeroDivisors Classical

def placeNorm {K : Type} [Field K] [NumberField K] (w : FinitePlace K) : ℝ :=
  (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

def Approximation : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (FinitePlace K))
  (t : FinitePlace K → K), ∀ ε > (0 : ℝ), ∃ a : K, (∀ w ∈ S, size (.inr w) (a - t w) ≤ ε) ∧
    ∀ w ∉ S, size (.inr w) a ≤ 1

def IdealOfExponents : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : FinitePlace K → ℤ),
  (Function.support e).Finite → ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
    (∀ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ ∀ w, size (.inr w) a ≤ placeNorm w ^ (-e w)) ∧
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = exp (∑ᶠ w, (e w : ℝ) * log (placeNorm w))

end AbcNumberFields.Polarised.Hull
