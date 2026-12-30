module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.RetractionStatements
public import AbcConjecture.NumberFields.SharpDiscriminant.ProductFormula.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.SharpDiscriminant.Core

theorem retraction_of_leaves (hE : InvClearEqn) (hD : InvClearDegree) (hR : RelationDegree) (hW : WittProductIso)
    (hC : CorrectionRelOf) (hT : CleanTaylorOf) (hP : RetractionPull) (h1 : RetractionOne)
    (hRD : RetractionDegreeOf) (hRT : RetractionRelationWeightOf) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), Retraction p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum hbar
  exact ⟨retraction p K n den num t, fun N A => hP p K n α β den num t N A, h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => hRD hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum hbar b A hb hA hV⟩

theorem rationalSystemTools_of_parts
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), Retraction p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), TaylorRelationWeightBound p K n) (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), BarLeibniz p K n) (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), PullFacts p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), Clear p K n) : RationalSystemLocalFacts :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n, hC p K n⟩

end AbcNumberFields.SharpDiscriminant.RationalSystems
