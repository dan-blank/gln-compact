module
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.BoundedExceptionalForm.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit.Sized

open AbcVojtaHyperbolicity AbcNumberFields.UniformBound IsDedekindDomain NumberField Real Module Height MvPolynomial

def CoeffNormAdd : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q

def CoeffNormMul : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), coeffNorm (P * Q) ≤ coeffNorm P * coeffNorm Q

def CoeffNormBind : Prop :=
  ∀ {σ τ : Type} (G : MvPolynomial σ ℤ) (f : σ → MvPolynomial τ ℤ) (L : ℕ), 1 ≤ L →
    (∀ v, coeffNorm (f v) ≤ L) → coeffNorm (bind₁ f G) ≤ coeffNorm G * L ^ G.totalDegree

def CoeffNormBindOf : Prop := CoeffNormAdd → CoeffNormMul → CoeffNormBind

def BoundedProd : Prop :=
  ∀ {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (g : ι → ℕ),
    (∀ i ∈ s, AbcNumberFields.V.EffectiveHeightInequalities.Bounded (g i) (f i)) →
      AbcNumberFields.V.EffectiveHeightInequalities.Bounded (∑ i ∈ s, g i) (∏ i ∈ s, f i)

def BoundedProdOf : Prop := CoeffNormMul → BoundedProd

end AbcNumberFields.LangStark.HallLangStarkExplicit.Sized
