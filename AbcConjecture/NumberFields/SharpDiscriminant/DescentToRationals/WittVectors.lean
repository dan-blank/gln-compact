module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.ProductFormulas
public import AbcConjecture.NumberFields.Vojta.Cover.Statement

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Loc
open Polynomial AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Core

structure Tab (R η ζ A : Type) (E : ζ → Type) where
  s : ∀ i, A → E i
  th : ∀ i, E i → R
  ep' : ∀ i, E i → R
  z : ∀ i, E i → R
  ep : A → R
  be : A → R
  coefficientMap₄ : A → R
  y : η → A → R
  ia : ζ → A → R
  ib : ζ → A → R
  vp : R
  β : R
  nv : R

end AbcNumberFields.SharpDiscriminant.Loc
