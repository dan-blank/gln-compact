import Mathlib

noncomputable section
namespace AutomorphicGLn.Family.Spherical
open Finset Classical

variable (N : ℕ)

def Short (l : ℕ → ℕ) : Prop := ∀ i, N < i → l i = 0

def wt (l : ℕ → ℕ) : ℕ := ∑ i ∈ range (N + 1), l i

def Strip (a b : ℕ → ℕ) : Prop := ∀ i, a i ≤ b i ∧ b (i + 1) ≤ a i

theorem finite_wt_le (m : ℕ) : {l | Short N l ∧ wt N l ≤ m}.Finite := by
  refine Set.Finite.of_finite_image (f := fun l (i : Fin (N + 1)) => l i) ((Set.finite_Iic fun _ => m).subset ?_) ?_
  · rintro _ ⟨l, hl, rfl⟩ i
    exact (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_range.2 i.2)).trans hl.2
  · intro a ha b hb h
    funext i
    by_cases hi : N < i
    · rw [ha.1 i hi, hb.1 i hi]
    · exact congrFun h ⟨i, by omega⟩

def parts (m : ℕ) : Finset (ℕ → ℕ) := (finite_wt_le N m).toFinset.filter (wt N · = m)

def smaller (l : ℕ → ℕ) : Finset (ℕ → ℕ) := (finite_wt_le N (wt N l)).toFinset.filter (Strip · l)

def larger (j : ℕ) (l : ℕ → ℕ) : Finset (ℕ → ℕ) := (parts N (wt N l + j)).filter (Strip l)

def up (j : ℕ) (w : (ℕ → ℕ) → ℂ) (l : ℕ → ℕ) : ℂ := ∑ μ ∈ larger N j l, w μ

def down (a : ℂ) (w : (ℕ → ℕ) → ℂ) (l : ℕ → ℕ) : ℂ := ∑ κ ∈ smaller N l, a ^ (wt N l - wt N κ) * w κ

variable {N} {l μ : ℕ → ℕ} {m j : ℕ} {w : (ℕ → ℕ) → ℂ}

end AutomorphicGLn.Family.Spherical
