import GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.Convergence
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Basic
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.Frames
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.DerivativeDecomposition

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity Newton
open Capelli (Weights HasCharacter HasParameters HasGLCommutators traceless capAt extend envelope special)
open Tail (commute_apply special_apply rightDer)
open Thom (W W_nice good)
open True.ResonantSeries (Scheme PartialSumsConverge IsStable)
open Leaf (isGL_rightD rightD_comm)
open scoped MatrixGroups

variable {n k N r : ℕ} {κ : Type} {σ u : ℝ}

variable {μ : Bool → Fin (k + 2) → ℂ} {F : κ → Weights (k + 2)}

structure Works (σ : ℝ) (μ : Bool → Fin (k + 2) → ℂ) (N : ℕ) (u : ℝ) (r : ℕ) (π : Scheme (k + 2)) : Prop where
  special (j) : π.op j ∈ special _
  settles {κ : Type} {V : κ → Forms (k + 2)} : IsSource σ μ N V → PartialSumsConverge r u fun j i => π.op j (V i)

variable (σ μ N u) in
def HasDerivativeLossCost (q : ℕ) (F : κ → Weights (k + 2)) : Prop := ∀ r π, Works σ μ N u (r + q) π → ∀ A ∈ ops _, A ∈ good (k + 2) 0 → ∀ L : Set ℂ, IsCompact L → (∀ b ∈ L, b ≠ 0) →
  PartialSumsConverge r u fun j (i : κ × L) => π.op j (extend i.2 (A (W (F i.1))))

theorem HasDerivativeLossCost.mono {p q} (h : HasDerivativeLossCost N σ u μ p F) (l : p ≤ q) : HasDerivativeLossCost N σ u μ q F := fun r π w => h r π ⟨w.1, fun v => (w.2 v).mono (by omega)⟩

theorem HasDerivativeLossCost.right {q} (h : HasDerivativeLossCost N σ u μ q F) (e) {a b} (ne : a ≠ b) : HasDerivativeLossCost N σ u μ (1 + q) fun i => rightDer e a b (F i) := fun r π w A o g L l z => by
  have (j) (c : L) (f) : π.op j (extend c (A (W (rightDer e a b f)))) = (Capelli.weyl e).R a b (π.op j (extend c (A (W f)))) := by
    rw [Tail.W_der e ne, special_apply (Capelli.ops_le_special o) e ne, special_apply (Capelli.extend_special (z c c.2)) e ne, special_apply (w.1 j) e ne]
  simp only [this]
  exact (h (r + 1) π (by rwa [add_assoc]) A o g L l z).right e ne

end FormsAsCovers.Summit.Tempered.Series
