import Mathlib

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open RealInnerProductSpace Finset
variable {F : Type} [Field F]

def point (d : F) (j : (Fˣ × F) × F) : F × F := (j.1.1 * j.2 + j.1.2 + d, j.2)

variable [Fintype F] [DecidableEq F] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (F) in
def lam : ℝ := (√(Fintype.card Fˣ))⁻¹

theorem sum_point {M : Type} [AddCommMonoid M] (d : F) (f : F × F → M) : ∑ j, f (point d j) = Fintype.card Fˣ • ∑ x, f x := by
  simp only [Fintype.sum_prod_type, point]
  refine sum_eq_card_nsmul fun a _ => ?_
  rw [sum_comm, sum_comm (f := fun x y => f (x, y))]
  exact sum_congr rfl fun t _ => ((Equiv.addLeft (a * t)).trans (.addRight d)).sum_comp fun x => f (x, t)

theorem sum_lines_le {Y : F × F → H} (h : ∑ x, Y x = 0) : ∑ l, ‖∑ t, Y (point 0 (l, t))‖ ^ 2 ≤ Fintype.card F * ∑ x, ‖Y x‖ ^ 2 := by
  have two (s t : F) : ∑ l : F × F, ⟪Y (l.1 * s + l.2, s), Y (l.1 * t + l.2, t)⟫ ≤
      ⟪∑ x, Y (x, s), ∑ x, Y (x, t)⟫ + if s = t then Fintype.card F * ∑ x, ‖Y (x, s)‖ ^ 2 else 0 := by
    split_ifs with e
    · subst e
      have (a : F) : ∑ b, ‖Y (a * s + b, s)‖ ^ 2 = _ := Equiv.sum_comp (.addLeft (a * s)) fun x => ‖Y (x, s)‖ ^ 2
      simp [Fintype.sum_prod_type, this]
    · rw [add_zero, sum_inner]; simp only [inner_sum, ← Fintype.sum_prod_type']
      refine (Fintype.sum_bijective (fun l : F × F => (l.1 * s + l.2, l.1 * t + l.2)) (Finite.injective_iff_bijective.1 ?_) _
        (fun x => ⟪Y (x.1, s), Y (x.2, t)⟫) fun _ => rfl).le
      intro l l' e'; grind
  calc _ ≤ ∑ l : F × F, ‖∑ t, Y (l.1 * t + l.2, t)‖ ^ 2 := by
        refine le_trans (by simp [point]) (sum_le_univ_sum_of_nonneg (s := univ.map (.prodMap ⟨_, Units.val_injective⟩ (.refl F))) fun _ => sq_nonneg _)
    _ = ∑ s, ∑ t, ∑ l : F × F, ⟪Y (l.1 * s + l.2, s), Y (l.1 * t + l.2, t)⟫ := by
        simp only [← real_inner_self_eq_norm_sq, sum_inner]; simp only [inner_sum]
        exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
    _ ≤ _ := by
        grw [two]; simp only [sum_add_distrib, ← inner_sum, ← Fintype.sum_prod_type_right, h]
        simp [Fintype.sum_prod_type_right, mul_sum]

theorem mixing {Y : F × F → H} (h : ∑ x, Y x = 0) (Z : Fˣ × F → H) :
    2 * ∑ j, ⟪Y (point 0 j), Z j.1⟫ ≤ lam F * (∑ j, ‖Y (point 0 j)‖ ^ 2 + ∑ j : _ × F, ‖Z j.1‖ ^ 2) := by
  have p : 0 < lam F * Fintype.card F := by unfold lam; positivity
  have e : lam F ^ 2 * Fintype.card Fˣ = 1 := by simp [lam]
  have := sum_nonneg fun l (_ : l ∈ univ) => sq_nonneg ‖∑ t, Y (point 0 (l, t)) - (lam F * Fintype.card F) • Z l‖
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul_of_nonneg p.le, mul_pow, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_inner] at this
  rw [sum_point 0 fun x => ‖Y x‖ ^ 2, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := Fˣ × F)]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  refine le_of_mul_le_mul_left ?_ p
  linear_combination this + sum_lines_le h - (Fintype.card F * ∑ x, ‖Y x‖ ^ 2) * e

end GaussianFoundations.Moduli.Matrices
