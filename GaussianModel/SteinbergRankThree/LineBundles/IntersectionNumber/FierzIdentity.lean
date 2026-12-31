import Mathlib

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Finset Function Equiv

variable {V : Type*}

abbrev Tri := Fin 5 × Fin 5 × Fin 5

def cross (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

namespace Tri

def map (π : Fin 5 → Fin 5) (A : Tri) : Tri := (π A.1, π A.2.1, π A.2.2)

abbrev Avoids (A : Tri) (v : Fin 5) : Prop := A.1 ≠ v ∧ A.2.1 ≠ v ∧ A.2.2 ≠ v

def area (A : Tri) (z : Fin 5 → ℝ × ℝ) : ℝ := cross (z A.2.1 - z A.1) (z A.2.2 - z A.1)

def sign : Tri → Tri → ℤ
  | (i, j, k), B => if B = (i, j, k) ∨ B = (j, k, i) ∨ B = (k, i, j) then 1 else if B = (j, i, k) ∨ B = (i, k, j) ∨ B = (k, j, i) then -1 else 0

theorem area_eq {A B : Tri} (h : A.sign B ≠ 0) (z) : A.area z = A.sign B * B.area z := by
  obtain ⟨i, j, k⟩ := A
  rw [sign] at h ⊢
  split_ifs at h ⊢ with a b
  · obtain rfl | rfl | rfl := a <;> simp [area, cross] <;> ring
  · obtain rfl | rfl | rfl := b <;> simp [area, cross] <;> ring
  · exact absurd rfl h

def size (A : Tri) (d : V → V → ℝ × ℝ) (J : Fin 5 → V) : ℝ := cross (d (J A.1) (J A.2.1)) (d (J A.1) (J A.2.2))

end Tri

def Adds (μ : (Fin 5 → V) → ℝ) (d : V → V → ℝ × ℝ) : Prop := ∀ J, μ J ≠ 0 → ∀ i j k, d (J j) (J k) = d (J i) (J k) - d (J i) (J j)

theorem Adds.size {μ d} (h : Adds (V := V) μ d) {J} (n : μ J ≠ 0) (i) (A : Tri) : A.size d J = A.area fun j => d (J i) (J j) := by
  rw [Tri.size, Tri.area, h J n i, h J n i A.1]

variable [Fintype V]

structure IsBalanced (μ : (Fin 5 → V) → ℝ) (d : Fin 3 → V → V → ℝ × ℝ) : Prop where
  symm (π : Perm (Fin 5)) (J) : μ (J ∘ π) = μ J
  adds (n) : Adds μ (d n)
  unit {A : Tri} {v J} : A.Avoids v → A.size (d 0) J ≠ 0 → ∑ x, μ (update J v x) = 0 ∧ ∀ n, ∑ x, μ (update J v x) • d n (J A.1) x = 0

def total (μ : (Fin 5 → V) → ℝ) (d : Fin 3 → V → V → ℝ × ℝ) (A B C D : Tri) : ℝ :=
  ∑ J, μ J * (A.size (d 0) J * B.size (d 0) J * C.size (d 1) J * D.size (d 2) J)

namespace IsBalanced

variable {μ : (Fin 5 → V) → ℝ} {d : Fin 3 → V → V → ℝ × ℝ} (h : IsBalanced μ d)
include h

theorem perm (A B C D A' B' C' D' : Tri) (s : ℤ) (k : s ≠ 0 ∧ ∃ π : Perm (Fin 5),
    (A.map π).sign A' * (B.map π).sign B' * (C.map π).sign C' * (D.map π).sign D' = s := by decide +kernel) :
    total μ d A B C D = s * total μ d A' B' C' D' := by
  obtain ⟨n, π, rfl⟩ := k
  simp only [mul_ne_zero_iff] at n
  rw [total, total, mul_sum, ← (arrowCongr π.symm (.refl V)).sum_comp]
  refine sum_congr rfl fun J _ => ?_
  change μ (J ∘ π) * ((A.map π).size _ J * (B.map π).size _ J * (C.map π).size _ J * (D.map π).size _ J) = _
  rw [h.symm]
  by_cases m : μ J = 0
  · simp [m]
  simp only [(h.adds _).size m 0, Tri.area_eq n.1.1.1, Tri.area_eq n.1.1.2, Tri.area_eq n.1.2, Tri.area_eq n.2]; push_cast; ring

end IsBalanced

end SteinbergRankThree.Bundles.Number
