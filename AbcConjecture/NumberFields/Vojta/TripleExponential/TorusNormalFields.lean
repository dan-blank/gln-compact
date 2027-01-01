module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Fibre
public import AbcConjecture.NumberFields.TorusDescent.TorusLattice

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.TorusTowers
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.V.Sharp (absAt)
open Fintype (card)

structure Locus (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] Locus.fintype

namespace Locus
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : Locus σ r)

def Size (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, Bounded g (𝓛.R i)) ∧ ∀ i, Bounded g (𝓛.ρ i)

def TangentTo (x v : σ ⊕ Fin r → ℚ) : Prop := ∀ i, ∑ l, evalAt 𝓛.c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure At (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, evalAt 𝓛.c x (𝓛.ρ i) = 0
  jacobian_ne : aeval x (jacobian fun i => subst 𝓛.c (𝓛.ρ i)) ≠ 0
  etale : EtaleAt (Finset.univ.map 𝓛.e) (fun i => subst 𝓛.c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, 𝓛.TangentTo x (V i)
  dual' : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  tangent' : ∀ k, 𝓛.TangentTo x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evalAt 𝓛.c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def Normal {r' : ℕ} (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
    (Λ : ℝ) : Prop :=
  (∀ b, 𝓛.TangentTo x (ν b)) ∧ (∀ z : σ → ℚ, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ Λ ∧ ∀ w, ∃ B : Fin 𝓛.s → σ ⊕ Fin r,
      (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
        ∀ l, absAt w (m₀ * ((ν b + Matrix.vecMul y A) l / x l)) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

end Locus

variable (a : ℕ) (G : ℕ → ℕ)

end AbcNumberFields.V.Four
