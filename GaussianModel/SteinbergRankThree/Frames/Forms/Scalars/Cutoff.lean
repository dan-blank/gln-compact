import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights
import GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Colourings

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set
open scoped NNReal

variable [Datum] {σ : Scale} {y : Hs}

variable (σ) in
structure Cutoff (Y : Set G) where
  Z : Set G
  V : Set Gt
  pt : Hs
  cost : ℕ
  g : σ → (Fin 2 → Hs) → Cl
  measurable : MeasurableSet Z
  subset : Z ⊆ Y
  bounded : IsCompact (closure Z)
  apart (γ : Γ) : ∀ x ∈ Z, γ • x ∈ Z → ∀ z ∈ region Hs 1, γ • z ∈ region Hs 1 → γ = 1
  isOpen : IsOpen V
  one_mem : 1 ∈ V
  compact : IsCompact (closure V)
  sparse : Sparse graphSpread V
  covered : V ⊆ onLeaf 1 '' Z
  pt_mem : pt ∈ region Hs 0
  cutoffConstantCostPos : 0 < cost
  isFn (i) : IsFn ⊥ (g i)
  nnnorm_pt (i) : ‖g i fun _ => pt‖₊ = 1
  le (R) : ∀ᶠ i in σ.𝒰, ∀ z ∈ region _ R, ‖g i z‖₊ * height z ^ 3 ≤ (canon (z 0) * canon (z 1)) ^ cost
  eq_zero {x x' δ} : x ∈ Z → x' ∈ Z → shift x x' δ ∈ V → δ ≠ 1 → ∀ᶠ i in σ.𝒰, ∀ z, z 1 = unitMat δ • z 0 → g i z = 0

end SteinbergRankThree.Lam
