import GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.EulerDerivative
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.PartialSums

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity Newton Finset
open Tail (Fine Soft Deg)
open Capelli (special)
open True.ResonantSeries (boundedPreservingSubalgebra)
open Polynomial (aeval)
open scoped Polynomial

variable {n : ℕ} {A B : FormOperator n} {T : ℝ → FormOperator n} {U V : ℕ → ℝ → FormOperator n} {R : ℝ} {c d e : ℤ} {Q : ℂ[X][X]} {F : FormOperator n → FormOperator n}

structure Nice (d : ℤ) (B : FormOperator n) : Prop where
  fine : Fine d B
  mem : B ∈ boundedPreservingSubalgebra n ⊓ special n

namespace Nice

theorem zero : Nice d (0 : FormOperator n) := ⟨.zero, zero_mem _⟩
theorem one : Nice 0 (1 : FormOperator n) := ⟨.one, one_mem _⟩
theorem add (a : Nice d A) (b : Nice d B) : Nice d (A + B) := ⟨a.1.add b.1, add_mem a.2 b.2⟩
theorem sub (a : Nice d A) (b : Nice d B) : Nice d (A - B) := ⟨a.1.sub b.1, sub_mem a.2 b.2⟩
theorem mul (a : Nice c A) (b : Nice d B) (h : c + d = e := by omega) : Nice e (A * B) := ⟨a.1.mul b.1 h, mul_mem a.2 b.2⟩
theorem sum {T : ℕ → FormOperator n} (s : Finset ℕ) (t : ∀ i, Nice d (T i)) : Nice d (∑ i ∈ s, T i) := sum_induction _ _ (fun _ _ => add) zero fun i _ => t i

end Nice

structure Tower (U : ℕ → ℝ → FormOperator n) : Prop where
  smooth (j W) : SmoothFam (U j · W)
  euler (j) : IsEuler (U j) (U (j + 1))

theorem Tower.sub (u : Tower U) (v : Tower V) : Tower fun j R => U j R - V j R :=
  ⟨fun j W z m => (u.1 j W z m).sub (v.1 j W z m), fun j W x R p => ((u.2 j W x R p).sub (v.2 j W x R p)).congr_deriv (smul_sub ..).symm⟩

inductive Shape : (FormOperator n → FormOperator n) → Prop
  | id : Shape fun G => G
  | left {F D} : D = d₁ ∨ D = d₂ → Shape F → Shape (D * F ·)
  | right {F D} : D = d₁ ∨ D = d₂ → Shape F → Shape (F · * D)
  | sub {F E} : Shape F → Shape E → Shape fun G => F G - E G

def leaves (n : ℕ) : Submodule ℂ (Forms n) := ⨆ k, onLeaf n k

theorem keeps_leaves (h : ∀ k, ∀ W ∈ onLeaf n k, ∃ k, B W ∈ onLeaf n k) : ∀ ⦃W⦄, W ∈ leaves n → B W ∈ leaves n :=
  show leaves n ≤ (leaves n).comap B from iSup_le fun k W w => Submodule.mem_iSup_of_mem _ (h k W w).choose_spec

theorem leaves_d (h : B = d₁ ∨ B = d₂) : ∀ ⦃W⦄, W ∈ leaves n → B W ∈ leaves n :=
  keeps_leaves fun _ _ w => by obtain rfl | rfl := h; exacts [⟨_, d₁_onLeaf w⟩, ⟨_, d₂_onLeaf w⟩]

theorem leaves_fine (h : Fine d B) : ∀ ⦃W⦄, W ∈ leaves n → B W ∈ leaves n := keeps_leaves fun k W w => ⟨k, h.leaf k W w⟩

namespace Shape

variable (f : Shape F)
include f

theorem add {E} (e : Shape E) : Shape fun G => F G + E G := by simpa using f.sub ((e.sub e).sub e)

end Shape

structure Image (Q : ℂ[X][X]) (c d : ℤ) (T T' : ℝ → FormOperator n) : Prop where
  soft : Soft c T'
  nice : ∀ R > 0, Nice d (T' R)
  eq {F : FormOperator n → FormOperator n} : Shape F → ∀ R > 0, ∀ W ∈ leaves n, project Q (F <| T ·) R W = F (T' R) W

end FormsAsCovers.Summit.Tempered.Series
