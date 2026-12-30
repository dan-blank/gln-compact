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

namespace Tab
variable {R η ζ A : Type} {E : ζ → Type} [CommRing R] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : Tab R η ζ A E)

def lag (i : ζ) (a : E i → R) : R[X] := ∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.th i σ'))

def yy : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → R := fun j a => T.ep a *
  j.elim ![1, T.vp, T.coefficientMap₄ a] (Sum.elim (T.y · a) fun v => ![T.th v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)

def forms : Set R :=
  {t | t = T.nv ∨
    (∃ i k, t = (∏ σ, (X - C (T.th i σ))).coeff k ∨ t = (T.lag i (T.ep' i)).coeff k ∨
      t = (T.lag i (T.ep' i * T.z i)).coeff k) ∨
    (∃ j k, t = (∏ a, (X - C (T.yy j a))).coeff k) ∨
    ∃ μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ, (∀ j, μ j < Fintype.card A) ∧ t = ∑ a, ∏ j, T.yy j a ^ μ j}
end Tab

end AbcNumberFields.SharpDiscriminant.Loc
