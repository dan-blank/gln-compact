module
public import AbcConjecture.NumberFields.Vojta.Effective.Bound
public import AbcConjecture.NumberFields.Vojta.GaussMap.Main
public import AbcConjecture.NumberFields.Vojta.Charts.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module

def Tangent {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval x (ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0

def tangentJac {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] (x : ι → F) (v : σ → ι → F) (I : σ → ι) : F :=
  (Matrix.of fun s t => v s (I t) / x (I t)).det

def PairBounded (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, AlgOfSize g (P.x ∘ T) (P.x b)) ∧ ∀ j, Bounded g (P.g j)

def CoverBounded (g : ℕ) {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : Charts.Cover P m k f) : Prop :=
  m + k + N + 𝒞.pieces + 𝒞.terms + 𝒞.den ≤ g ∧ (∀ t, Bounded g (𝒞.s t) ∧ Bounded g (𝒞.r t)) ∧
    (∀ t i a, Bounded g (𝒞.c t i a)) ∧ ∀ t a l i, QuotOfSize g P.x (𝒞.u t a l i)

end AbcNumberFields.V.EffectiveHeightInequalities
