import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset Fintype
open scoped BigOperators

variable {k M σ τ α : Type} [Field k] [AddCommGroup M] [Module k M] [Fintype σ] [Fintype τ]

inductive IsPoly (D : σ → ℕ) : ((σ → k) → M) → Prop
  | monomial {d : σ → ℕ} (c : M) : d ≤ D → IsPoly D fun x => (∏ i, x i ^ d i) • c
  | add {f g} : IsPoly D f → IsPoly D g → IsPoly D fun x => f x + g x

namespace IsPoly
variable {D D' : σ → ℕ} {f : (σ → k) → M} {g : (σ → k) → k}

theorem mono (h : IsPoly D f) (l : D ≤ D') : IsPoly D' f := by
  induction h with
  | monomial c m => exact .monomial c (m.trans l)
  | add _ _ a b => exact a.add b

theorem const (c : M) : IsPoly D fun _ : σ → k => c := by
  simpa using monomial (k := k) (d := 0) (D := D) c fun _ => Nat.zero_le _

theorem smul (a : IsPoly D g) (b : IsPoly D' f) : IsPoly (D + D') fun x => g x • f x := by
  induction a with
  | add _ _ a b => simpa only [add_smul] using a.add b
  | monomial c l =>
    induction b with
    | add _ _ a b => simpa only [smul_add] using a.add b
    | monomial c' l' =>
      convert monomial (k := k) (c • c') (add_le_add l l') using 2
      simp only [smul_smul, smul_eq_mul, Pi.add_apply, pow_add, prod_mul_distrib]
      rw [mul_right_comm]

theorem sum {s : Finset α} {f : α → (σ → k) → M} (h : ∀ a ∈ s, IsPoly D (f a)) : IsPoly D fun x => ∑ a ∈ s, f a x := by
  induction s using Finset.cons_induction with
  | empty => exact const _
  | cons a s _ ih => simpa only [sum_cons] using (h a (by simp)).add (ih fun b m => h b (by simp [m]))

theorem prod {s : Finset α} {D : α → σ → ℕ} {g : α → (σ → k) → k} (h : ∀ a ∈ s, IsPoly (D a) (g a)) :
    IsPoly (∑ a ∈ s, D a) fun x => ∏ a ∈ s, g a x := by
  induction s using Finset.cons_induction with
  | empty => exact const _
  | cons a s _ ih => simpa only [sum_cons, prod_cons, smul_eq_mul] using (h a (by simp)).smul (ih fun b m => h b (by simp [m]))

theorem const_mul (h : IsPoly D g) (c : k) : IsPoly D fun x => c * g x := by simpa using (const (D := 0) c).smul h

theorem comp (h : IsPoly D f) {Δ : τ → ℕ} {Φ : (τ → k) → σ → k} (p : ∀ i, IsPoly Δ (Φ · i)) :
    IsPoly (∑ i, D i • Δ) fun u => f (Φ u) := by
  induction h with
  | add _ _ a b => exact a.add b
  | @monomial d c l =>
    have q (i) : IsPoly (D i • Δ) (Φ · i ^ d i) :=
      mono (D := d i • Δ) (by simpa using prod (s := range (d i)) fun _ _ => p i) fun j => Nat.mul_le_mul_right _ (l i)
    simpa only [add_zero] using (prod (s := univ) fun i _ => q i).smul (const (D := 0) c)

end IsPoly

variable [DecidableEq σ] {W : σ → Finset k} {w x : σ → k}

open Classical in
def lag (W : σ → Finset k) (w x : σ → k) : k := ∏ i, ∏ a ∈ (W i).erase (w i), (w i - a)⁻¹ * (x i - a)

omit [DecidableEq σ] in
@[simp] theorem lagrange_basis_self : lag W w w = 1 := by
  classical exact Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ m => inv_mul_cancel₀ (sub_ne_zero.2 (ne_of_mem_erase m).symm)

end FormsAsCovers.Blur.Zero
