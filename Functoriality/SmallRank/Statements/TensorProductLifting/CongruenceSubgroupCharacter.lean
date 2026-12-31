import Mathlib

namespace TensorProductLifting.W
variable {k : Type} [NontriviallyNormedField k] {m : ℕ}

def Near (r : ℝ) (g : GL (Fin m) k) : Prop := ∀ i j, ‖(g.val - 1) i j‖ ≤ r
def Up (r : ℝ) (b : GL (Fin m) k) : Prop :=
  (∀ i j, j < i → b.val i j = 0) ∧ ∀ i, ‖b.val i i - 1‖ ≤ r
noncomputable def chi (ψ : AddChar k ℂ) (β : Fin m → k) (g : GL (Fin m) k) : ℂ :=
  ψ (∑ i, β i * (g.val i i - 1))
def diagonalTorusElement (d : Fin m → kˣ) : GL (Fin m) k :=
  ⟨Matrix.diagonal fun i => d i, Matrix.diagonal fun i => ((d i)⁻¹ : kˣ),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩

structure Setup (p : k) (ψ : AddChar k ℂ) (β : Fin m → k) : Prop where
  p0 : p ≠ 0
  p1 : ‖p‖ < 1
  triv : ∀ x, ‖x‖ ≤ 1 → ψ x = 1
  cond : ∃ z, ψ z ≠ 1 ∧ ∀ y : k, 1 < ‖y‖ → ‖z‖ ≤ ‖y‖
  bd : ∀ i, ‖β i * p ^ 2‖ ≤ 1
  sep : ∀ i j, i ≠ j → ‖(β i - β j) * p ^ 2‖ = 1

variable {V : Type} [AddCommGroup V] [Module ℂ V]
def Smooth (π : Representation ℂ (GL (Fin m) k) V) : Prop :=
  ∀ y, ∃ δ > 0, ∀ g, Near δ g → π g y = y
def ker (π : Representation ℂ (GL (Fin m) k) V) (p : k) (ψ : AddChar k ℂ) (β : Fin m → k) :
    Submodule ℂ V := Submodule.span ℂ {v | ∃ b y, Up ‖p‖ b ∧ v = π b y - chi ψ β b • y}
end TensorProductLifting.W

namespace TensorProductLifting
open W
def FrobeniusReciprocityEmbedding : Prop :=
  ∀ (k : Type) [NontriviallyNormedField k] (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin m) k) V) (f : V →ₗ[ℂ] ℂ),
    (∀ U : Submodule ℂ V, (∀ g, ∀ v ∈ U, π g v ∈ U) → U = ⊥ ∨ U = ⊤) → f ≠ 0 →
    ∀ y, (∀ g, f (π g y) = 0) → y = 0
end TensorProductLifting
