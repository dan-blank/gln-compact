import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.HighestWeight
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.LeftDerivation
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Basic
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.Projection

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Asymptotics Filter Topology
open Polynomial hiding X
open Series (leaves leaves_d leaves_fine)

variable {n k K : ℕ} {κ : Type} {H σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {c d : ℤ} {X : Forms n}

def degrees (n K : ℕ) : Submodule ℂ (Forms n) :=
  ⟨⟨⟨{X | IsDegree K X}, fun a b x s h => by simp [a x s h, b x s h]⟩, fun _ _ _ => rfl⟩, fun _ _ a x s h => by simp [a x s h]⟩

variable (k) in
abbrev Source := {W : Forms (k + 2) // Capelli.Slides W ∧ IsDegree (2 * k + 2) W}

def Towers (T : ℝ → FormOperator (k + 2)) (V : Source k → Forms (k + 2)) (c : ℤ) : Prop :=
  ∀ d B, Deg d B → ∃ X, Tower (c + d) X ∧ ∀ W : Source k, ∀ x ∈ dom _, ∀ R > 0, B (T R (V W)) x ∅ = X 0 R W x ∅

variable {T U : ℝ → FormOperator (k + 2)}

theorem Tower.right {X} {A : FormOperator n} (h : Tower c X) (a : A ∈ ops n) : Tower c fun i R => X i R * A := by
  induction h with
  | mono φ l b => simpa only [mul_assoc] using Tower.mono φ l (mul_mem b a)
  | zero => simp only [Pi.zero_apply, zero_mul]; exact .zero
  | add _ _ p q => simpa only [Pi.add_def, add_mul] using p.add q

structure IsStep (T : ℝ → FormOperator (k + 2)) (c : ℤ) (K : ℕ) : Prop where
  soft : Soft (c + 1) T
  towers : Towers T (·.1) c
  mem (W : Source k) (R) : T R W ∈ leaves _ ⊓ degrees _ K

namespace IsStep

variable (h : IsStep T c K)
include h

theorem add (j : IsStep U c K) : IsStep (fun R => T R + U R) c K := ⟨h.soft.add j.soft, fun d B b =>
  let ⟨_, s, e⟩ := h.towers d B b; let ⟨_, t, f⟩ := j.towers d B b; ⟨_, s.add t, fun W x m R p => by simp [e W x m R p, f W x m R p]⟩, fun W R => add_mem (h.mem W R) (j.mem W R)⟩

end IsStep

variable (o : 0 ≤ σ) (lt : σ < 4⁻¹) (sep : Separates σ μ)
include o lt sep

end FormsAsCovers.Summit.Tempered.Leaf
