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

def g' (i : ζ) (σ : E i) : R := ∏ σ' ∈ Finset.univ.erase σ, (T.th i σ - T.th i σ')

def lag (i : ζ) (a : E i → R) : R[X] := ∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.th i σ'))

def yy : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → R := fun j a => T.ep a *
  j.elim ![1, T.vp, T.coefficientMap₄ a] (Sum.elim (T.y · a) fun v => ![T.th v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)

def TableEntryRelations (k₁ k₂ : ℕ) : Prop :=
  (∀ i a, T.ia i a * T.g' i (T.s i a) = T.vp ∧ T.ib i a * (T.ep' i (T.s i a) * T.g' i (T.s i a)) = T.vp) ∧
    (∀ a, T.coefficientMap₄ a * T.β * T.vp ^ (k₁ + 1) = T.be a) ∧ T.nv * ∑ a, T.ep a ^ k₂ = T.vp

def forms : Set R :=
  {t | t = T.nv ∨
    (∃ i k, t = (∏ σ, (X - C (T.th i σ))).coeff k ∨ t = (T.lag i (T.ep' i)).coeff k ∨
      t = (T.lag i (T.ep' i * T.z i)).coeff k) ∨
    (∃ j k, t = (∏ a, (X - C (T.yy j a))).coeff k) ∨
    ∃ μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ, (∀ j, μ j < Fintype.card A) ∧ t = ∑ a, ∏ j, T.yy j a ^ μ j}
end Tab

def k2 (c κ₀ k : ℕ) : ℕ := 2 * c * (k + κ₀) + 1

def SplitPointIdentity : Prop :=
  ∀ δ n : ℕ, ∃ cA : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (κ₀ k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : Tab (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : O K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.TableEntryRelations (cA * κ₀) (k2 cA κ₀ k) → T.vp.coeff 0 ≠ 0 →
    T.forms ⊆ Set.range r → R ∈ weightedDegreeLE p _ K 1 k → R ∈ weightedDegreeLE p _ K (Sum.elim 0 1) κ₀ →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ AbcNumberFields.V.Cover.jetSpan p K n r (2 * k2 cA κ₀ k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

end AbcNumberFields.SharpDiscriminant.Loc
