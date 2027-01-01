import GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Slice
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {P : Pencil D} {E N O T X Y C : D} {θ φ α w q c ω m a b e A B : ℝ} {k n : ℕ} {g τ μ : D → ℝ}
open Shear (Natural IsTest)

theorem proj_le_width (h : σ.Between (φ - α) φ E) (p : 0 ≤ α) (l : α ≤ π) : σ.proj (φ - π / 2) E ≤ α * σ.mass E := by
  by_cases z : IsZero E; · simp [(σ.proj_additive _).zero z, σ.mass_zero z]
  obtain ⟨-, t, ⟨_, _⟩, e⟩ := σ.proj_sector h z
  grw [e, show t - (φ - π / 2) = π / 2 - (φ - t) by ring, cos_pi_div_two_sub, sin_le (by linarith), mul_comm, ← σ.norm_Z_le]; gcongr; linarith

variable (σ P) in
def Next (g τ : D → ℝ) (M : D) (n : ℕ) (a b e : ℝ) : Prop := ∀ ⦃φ X Y C⦄, IsExt X Y C → Made σ P φ M n X → Made σ P φ M n Y →
  σ.Between (φ - 5 * π / 6) φ X → σ.Between (φ - 5 * π / 6) φ Y → |τ C| ≤ a * σ.mass C + b * (g X + g Y) + e

variable (σ P) in
structure Roof (k : ℕ) (η : ℝ) (f : O ⟶ X ⊞ X) : Prop where
  graph : σ.mass (cone (f ≫ biprod.fst)) ≤ η
  spans : ∃ (T : D) (n : ℕ) (γ : Fin n → (T ⟶ O)) (ν : Fin n → _), (∀ i, Natural (P.T k) (ν i)) ∧ σ.mass (cone (∑ i, γ i ≫ f ≫ ν i _)) ≤ η

end FormsAsCovers.Rate.Fast
