import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.RescaledMeans

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Mean

open Infinity MeasureTheory Finset
open Newton (wirtingerDeriv tw invertibles)
open Capelli (Mat Weights leftDer leftFunDerivation)
open Matrix (of)
open scoped ContDiff

variable {k : ℕ} {φ : (Fin (k + 1) → ℂ) → ℂ} {σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ}

def second (i : Fin (k + 2)) : ℝ := first i + ((if i = 1 then 1 else 0) - (k + 2 : ℝ)⁻¹)

def point (t l : ℝ) : Mat (k + 2) := of.symm (diag fun i => -(t * first i + l * second i : ℂ)).1

variable (φ) in
def avg (s : ℂ) (t l : ℝ) : Weights (k + 2) →ₗ[ℂ] ℂ := ⟨⟨fun u => lift φ (stretch s u) (point t l), by simp⟩, by simp⟩

variable (σ μ) in
def Small (S : ℂ → ℝ → ℝ → Prop) (B : ℂ → ℝ → ℝ → ℝ) (D : Module.End ℂ (Weights (k + 2))) : Prop :=
  ∃ N, ∀ ⦃κ : Type⦄ ⦃u : κ → _⦄ ⦃φ⦄, IsCoef σ μ N u → Kernels φ → ∃ C ≥ 0, ∀ i s t l, S s t l → ‖avg (φ i) s t l (D (u i))‖ ≤ C * (B s t l).exp

namespace Small

variable {S S' : ℂ → ℝ → ℝ → Prop} {B B' : ℂ → ℝ → ℝ → ℝ} {D E : Module.End ℂ (Weights (k + 2))}

theorem zero : Small σ μ S B 0 := ⟨0, fun _ _ _ _ _ => ⟨0, by simp⟩⟩

variable (h : Small σ μ S B D)
include h

theorem add (x : Small σ μ S B E) : Small σ μ S B (D + E) := by
  obtain ⟨⟨N, h⟩, M, x⟩ := And.intro h x
  refine ⟨N + M, fun _ _ _ a b => ?_⟩
  obtain ⟨⟨C, _, h⟩, C', _, x⟩ := And.intro (h (a.mono (by simp)) b) (x (a.mono (by simp)) b)
  exact ⟨C + C', by positivity, fun i s t l m => by simpa [add_mul] using norm_add_le_of_le (h i s t l m) (x i s t l m)⟩

theorem mul (m : E ∈ finiteOrder σ μ) : Small σ μ S B (D * E) := let ⟨N, h⟩ := h; (m N).imp fun _ m _ _ _ a => h (m a)

theorem congr (e : ∀ u, Capelli.HasCharacter μ u → E u = D u) : Small σ μ S B E := h.imp fun _ h _ _ _ a b => by simpa only [e _ (a.character _)] using h a b

theorem min (x : Small σ μ S' B' D) {T A} (le : ∀ s t l, T s t l → S s t l ∧ B s t l ≤ A s t l ∨ S' s t l ∧ B' s t l ≤ A s t l) : Small σ μ T A D := by
  obtain ⟨⟨N, h⟩, M, x⟩ := And.intro h x
  refine ⟨N + M, fun _ _ _ a b => ?_⟩
  obtain ⟨⟨C, _, h⟩, C', _, x⟩ := And.intro (h (a.mono (by simp)) b) (x (a.mono (by simp)) b)
  refine ⟨C + C', by positivity, fun i s t l m => ?_⟩
  obtain ⟨m, le⟩ | ⟨m, le⟩ := le s t l m
  exacts [(h i s t l m).trans (by gcongr; linarith), (x i s t l m).trans (by gcongr; linarith)]

theorem mono (le : ∀ s t l, S' s t l → S s t l ∧ B s t l ≤ B' s t l) : Small σ μ S' B' D := h.min h fun s t l m => .inl (le s t l m)

end Small

variable {A : Type*} [CommRing A] [Algebra ℂ A] {ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))}

def small (fin : ∀ a, ρ a ∈ finiteOrder σ μ) (S : ℂ → ℝ → ℝ → Prop) (B : ℂ → ℝ → ℝ → ℝ) : Ideal A where
  carrier := {a | Small σ μ S B (ρ a)}
  zero_mem' := by simpa using .zero
  add_mem' x y := by simpa using Small.add x y
  smul_mem' a _ x := by simpa [mul_comm a] using Small.mul x (fin a)

end FormsAsCovers.Summit.Tempered.Mean
