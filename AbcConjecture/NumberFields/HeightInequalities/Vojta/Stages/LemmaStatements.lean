module
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Vojta.Stages
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V.Rational
open AbcNumberFields.UniformInequality (lh lD)

def FormOfRelation : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ), Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ) (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, lh (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 → HasForm κ L y

end AbcNumberFields.Extra.Vojta.Stages
