import AbcConjecture.NumberFields.UniformHeightBounds.Main

namespace AbcNumberFields.Family

def grow (e : ℕ → ℕ) (n : ℕ) : ℕ := n + (e n + 1) ^ (e n + 1)
def sizeAt (e : ℕ → ℕ) (n j : ℕ) : ℕ := (grow e)^[j] n
def supTo (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := (Finset.range (n + 1)).sup fun j => B (sizeAt e n j) d
def isolatedConst (n : ℕ) : ℕ := (n + 2) ^ (2 * (n + 2) ^ 2)
def universalSize (n : ℕ) : ℕ := (n + 3) * (n + 4) ^ (n + 3) + n + 4
def nullDegree (q m : ℕ) : ℕ := q * m ^ 2 ^ q + 1
def mapConst (q m : ℕ) : ℕ := (nullDegree q m + 1) ^ (2 * q)
def slope (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (n + 1) * isolatedConst (sizeAt e (universalSize n) (universalSize n)) + universalSize n + 1 + 8 * (n + 1) ^ 3 +
    mapConst 3 (n + 2) * (n + 1)
def lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := supTo e B (universalSize n) d

end AbcNumberFields.Family

noncomputable section
namespace AbcNumberFields.Family
open NumberField Height MvPolynomial Module GaussHyp

open Classical in
def logMinor {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (Λ : Set ι) (x : ι → F) (v : σ → ι → F)
    (I J : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det * ∏ t, if I t ∈ Λ then x (J t) / x (I t) else 1

def GaussBound (poles : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν L : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L] [DecidableEq L]
    (β : σ ⊕ ν → L) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Λ : Set (σ ⊕ ν)), poles ∨ Λ = ∅ → Fintype.card (σ ⊕ ν) ≤ n →
    (∀ i, Small β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), finrank ℚ F ∈ 𝒟 →
      (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Small (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 = β ∘ .inl} =>
          logMinor Λ x v p.1.1 p.1.2) ≤
          ∑ s, blockHeight β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, blockHeight β x b + poleCount β Λ x +
            B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def GaussBoundOfWith : Prop := ∀ e C, GaussWith e C → GaussBound False Set.univ e C C

section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

structure State (β : τ → Bool) (x : τ → F) (n : ℕ) where
  D : Finset τ
  R : τ → MvPolynomial τ ℤ
  small : ∀ l ∈ D, Small β n (R l)
  zero : ∀ l ∈ D, aeval x (R l) = 0
  jacobian : (Matrix.of fun i j : D => aeval x (pderiv j.1 (R i.1))).det ≠ 0
  base : ∀ l ∈ D, β l = true → ∀ l' ∈ (R l).vars, β l' = true

end State

def ComputableBounds : Prop := ∀ e C, Computable e → Computable₂ C → Computable (slope e) ∧ Computable₂ (lift e C)

end AbcNumberFields.Family
