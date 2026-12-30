module
public import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.LemmaStatements

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Vojta.Stages
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V.Rational
open AbcNumberFields.UniformInequality (lh lD)
open AbcNumberFields.V (evalAt)

def EvalSpecialize : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (evalAt c x g)

def DenBarNeZero : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n → (eval x den).coeff 0 ≠ 0 →
    denBar p K n (β := β) den ≠ 0

end AbcNumberFields.Extra.Vojta.Stages
