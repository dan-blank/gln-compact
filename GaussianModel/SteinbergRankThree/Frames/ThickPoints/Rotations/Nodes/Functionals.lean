import GaussianModel.SteinbergRankThree.Lamination.Ordinary.Main
import GaussianModel.SteinbergRankThree.Lamination.Space

noncomputable section

namespace SteinbergRankThree.Rotations
open Maass Half Lam Filter Set IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {𝕜 : Coef} {p : Hs} {ρ n : ℕ} {M η : ℝ}

@[ext] structure Quad where
  val : Fin 2 ⊕ Fin 2 → Cl

@[reducible] instance : Leaf Quad where
  Var := Fin 2 ⊕ Fin 2
  coord := Quad.val
  walls := ∅
  isWall := by simp
  coord_injective _ _ := Quad.ext
  exists_coord x := iff_of_true ⟨⟨x⟩, rfl⟩ (by simp)
  bdd := by simp

namespace Quad

instance instZero : Zero Quad := ⟨⟨0⟩⟩

@[simp] theorem coord_eq (x : Quad) : coord x = x.val := rfl
@[simp] theorem val_zero : val 0 = 0 := rfl

end Quad

structure Trial (p : Hs) (ρ : ℕ) where
  w : Hs
  F : Quad → Cl
  near : w ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2))
  isFn : IsFn ⊥ F
  le : ∀ x ∈ disc 0 ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 1)), ‖F x‖₊ ≤ 1

variable {S S' T : σ → Set (Trial p ρ → Cl)}

end SteinbergRankThree.Rotations
