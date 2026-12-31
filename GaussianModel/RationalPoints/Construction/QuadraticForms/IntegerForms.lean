import GaussianModel.RationalPoints.Construction.QuadraticForms.Mixture
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
namespace GaussianFoundations.Points.Construction
open Matrix Mixture
open scoped NNReal ENNReal
variable {Λ J : Type*} [AddCommGroup Λ] [Fintype J] [DecidableEq J]

variable (Λ) in
def intForms : Submodule ℝ (Λ → ℝ) where
  carrier := {f | ∀ t v, f (t + v) + f (t - v) = 2 * f t + 2 * f v}
  zero_mem' := by simp
  add_mem' h k t v := by simp only [Pi.add_apply]; linarith [h t v, k t v]
  smul_mem' c f h t v := by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * h t v

def quad (A : Matrix J J ℝ) (s : J → ℝ) : ℝ := s ⬝ᵥ A *ᵥ s

namespace IntForm
section
variable {f : Λ → ℝ}

theorem zero (h : f ∈ intForms Λ) : f 0 = 0 := by have := h 0 0; simp at this; linarith
theorem neg (h : f ∈ intForms Λ) (t) : f (-t) = f t := by have := h 0 t; simp [zero h] at this; linarith

theorem exists_bil (h : f ∈ intForms Λ) : ∃ B : Λ →+ Λ →+ ℝ, (∀ t v, B t v = (f (t + v) - f t - f v) / 2) ∧ ∀ t, B t t = f t := by
  have key (x y z) : f (x + y + z) = f (x + y) + f (x + z) + f (y + z) - f x - f y - f z := by
    linear_combination (norm := (abel_nf; ring)) (h (x + y) z + h (x + z) y - h x (y - z)) / 2 - h y z
  refine ⟨.mk' (fun t => .mk' (fun v => (f (t + v) - f t - f v) / 2) fun _ _ => by rw [← add_assoc, key]; ring) fun _ _ => by ext; simp [key]; ring, fun _ _ => rfl, fun t => ?_⟩
  have := h t t
  simp [zero h] at this ⊢; linarith

theorem zsmul (h : f ∈ intForms Λ) (k : ℤ) (t) : f (k • t) = k ^ 2 * f t := by obtain ⟨B, -, e⟩ := exists_bil h; simp [← e, sq, mul_assoc]

end

variable {f : (J → ℤ) → ℝ}

def matrix : ((J → ℤ) → ℝ) →ₗ[ℝ] Matrix J J ℝ where
  toFun f := .of fun i j => (f (Pi.single i 1 + Pi.single j 1) - f (Pi.single i 1) - f (Pi.single j 1)) / 2
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

theorem isSymm_matrix (f : (J → ℤ) → ℝ) : (matrix f).IsSymm := .ext fun i j => by simp [matrix, add_comm, sub_right_comm]

theorem quad_matrix (h : f ∈ intForms _) (t : J → ℤ) : quad (matrix f) (t ·) = f t := by
  obtain ⟨B, b, e⟩ := exists_bil h
  have k : t = ∑ i, t i • Pi.single i 1 := pi_eq_sum_univ' t
  have m (i j) : matrix f i j = B (Pi.single i 1) (Pi.single j 1) := (b ..).symm
  conv_rhs => rw [← e, k, map_sum B, AddMonoidHom.finsetSum_apply]
  simp only [map_sum, map_zsmul, AddMonoidHom.smul_apply, quad, dotProduct, mulVec, m, Finset.mul_sum]
  congr! 2; simp only [zsmul_eq_mul]; ring

theorem quad_mem (A : Matrix J J ℝ) : (fun t : J → ℤ => quad A (t ·)) ∈ intForms _ := fun t v => by
  simp only [quad, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr! 2; simp; ring

theorem matrix_quad {A : Matrix J J ℝ} (h : A.IsSymm) : (matrix fun t : J → ℤ => quad A (t ·)) = A := by
  ext i j
  simp [matrix, quad, dotProduct, mulVec, Pi.single_apply, mul_add, add_mul, Finset.sum_add_distrib, h.apply i j]; ring

end IntForm

namespace Mixture
variable {P P' : Mixture (J → ℤ)} {X : Matrix J J ℝ}

omit [DecidableEq J] in
theorem eval_quad {D : Type*} (P : Mixture D) (u : D → J → ℝ) (h : ∀ i j, (P.eval fun s => u s i * u s j) = X i j) (A) : (P.eval fun s => quad A (u s)) = (A * X).trace := by
  simp only [trace, diag, Matrix.mul_apply, ← h, ← eval_const_mul, ← eval_fun_sum, quad, dotProduct, mulVec, Finset.mul_sum]
  congr! 4; ring

open scoped MatrixOrder in
theorem exists_sub_posSemidef (h : X.PosDef) : ∃ c : ℝ≥0, 0 < c ∧ (X - (c : ℝ) • 1).PosSemidef := by
  cases subsingleton_or_nontrivial (Matrix J J ℝ)
  · exact ⟨1, one_pos, Subsingleton.elim X (X - _) ▸ h.posSemidef⟩
  obtain ⟨c, p, k⟩ := (CFC.exists_pos_algebraMap_le_iff (a := X) h.1).2 fun _ => h.isStrictlyPositive.spectrum_pos
  exact ⟨.mk c p.le, p, by rwa [Algebra.algebraMap_eq_smul_one] at k⟩

def moment (P : Mixture (J → ℤ)) : Matrix J J ℝ := .of fun i j => P.eval fun t => t i * t j

section
omit [Fintype J] [DecidableEq J]
@[simp] theorem moment_zero : moment (0 : Mixture (J → ℤ)) = 0 := by ext; simp [moment]
@[simp] theorem moment_add : moment (P + P') = P.moment + P'.moment := by ext; simp [moment]
@[simp] theorem moment_smul (c : ℝ≥0) : moment (c • P) = (c : ℝ) • P.moment := by ext; simp [moment]
theorem moment_dirac (t : J → ℤ) : moment (dirac t) = vecMulVec (t · : J → ℝ) (t · : J → ℝ) := by ext; simp [moment, vecMulVec_apply]
end

theorem eval_eq_trace {f} (h : f ∈ intForms _) : P.eval f = (IntForm.matrix f * P.moment).trace := by
  simpa only [IntForm.quad_matrix h] using eval_quad P (fun t i => t i) (X := P.moment) (fun _ _ => rfl) (IntForm.matrix f)

theorem moment_basis : moment (∑ j : J, dirac (Pi.single j 1)) = 1 := by ext; simp [moment, Pi.single_apply, one_apply]

theorem positive_basis : Positive (intForms (J → ℤ)) (∑ j, dirac (Pi.single j 1)) := .of_le fun t => by
  induction t using Pi.single_induction with
  | zero => exact ⟨0, Agree.le fun f m => by simp [IntForm.zero m]⟩
  | add t v a b =>
    obtain ⟨A, a⟩ := a; obtain ⟨B, b⟩ := b
    refine ⟨2 * (A + B), .trans ⟨dirac (t - v), fun f m => ?_⟩ (by rw [mul_smul, add_smul]; exact (a.add b).smul 2)⟩
    simp [m t v]
  | single j k =>
    refine ⟨‖(k : ℝ)‖₊ ^ 2, .trans (Agree.le fun f m => ?_) (.smul (by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; exact Mixture.le_add_right) _)⟩
    simpa [-zsmul_eq_mul, ← Pi.single_smul'] using IntForm.zsmul m k (Pi.single j 1)

theorem exists_round (x : J → ℝ) : ∃ P, moment P = vecMulVec x x + 1 := by
  suffices ∀ (s : Finset J) (x : J → ℝ), (∀ j ∉ s, ∃ k : ℤ, k = x j) → ∃ P, moment P = vecMulVec x x + moment (∑ j ∈ s, dirac (Pi.single j 1)) by
    simpa only [moment_basis] using this .univ x (by simp)
  intro s
  induction s using Finset.induction with
  | empty => intro x h; choose t h using fun j => h j (by simp); exact ⟨dirac t, by simp [moment_dirac, h]⟩
  | insert j s n ih =>
    intro x h
    have step (k : ℤ) := ih (fun i => x i + (k - x j) * (Pi.single j 1 : J → ℤ) i) fun i m => by
      obtain rfl | ne := eq_or_ne i j
      exacts [⟨k, by simp⟩, by simpa [ne] using h i (by simp [*])]
    obtain ⟨A, a⟩ := step ⌊x j⌋
    obtain ⟨B, b⟩ := step (⌊x j⌋ + 1)
    have p := Int.fract_nonneg (x j)
    have q := sub_nonneg.2 (Int.fract_lt_one (x j)).le
    refine ⟨NNReal.mk _ q • A + NNReal.mk _ p • B + NNReal.mk (1 - Int.fract (x j) + Int.fract (x j) ^ 2) (by positivity) • dirac (Pi.single j 1), ?_⟩
    ext
    simp only [Finset.sum_insert n, moment_add, moment_smul, a, b, moment_dirac, NNReal.coe_mk, Int.fract, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    push_cast; ring

theorem exists_near (h : X.PosSemidef) {c : ℝ} (p : 0 < c) : ∃ P, moment P = X + c • 1 := by
  obtain ⟨n, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.1 h
  refine Finset.sum_induction _ (fun X : Matrix J J ℝ => ∀ c : ℝ, 0 < c → ∃ P, moment P = X + c • 1) (fun X Y a b c p => ?_) (fun c p => ?_) (fun i _ c p => ?_) c p
  · obtain ⟨A, a⟩ := a _ (half_pos p); obtain ⟨B, b⟩ := b _ (half_pos p)
    exact ⟨A + B, by rw [moment_add, a, b]; module⟩
  · exact ⟨NNReal.mk c p.le • ∑ j, dirac (Pi.single j 1), by simp [moment_basis]⟩
  · obtain ⟨P, k⟩ := exists_round ((√c)⁻¹ • v i)
    exact ⟨NNReal.mk c p.le • P, by simp [k, smul_smul, ← mul_inv, -_root_.mul_inv_rev, p.le, p.ne']⟩

theorem exists_moment (h : X.PosDef) : ∃ P, Positive (intForms (J → ℤ)) P ∧ P.moment = X := by
  obtain ⟨c, p, k⟩ := exists_sub_posSemidef h
  obtain ⟨P, e⟩ := exists_near k (c := c / 2) (by positivity)
  refine ⟨_, (positive_basis.smul (half_pos p)).add_left P, ?_⟩
  rw [moment_add, moment_smul, moment_basis, e]; push_cast; module

end Mixture

theorem IntForm.posSemidef {f : (J → ℤ) → ℝ} (h : f ∈ intForms _) (p : ∀ t, 0 ≤ f t) : (matrix f).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (isSymm_matrix f) fun x => ?_
  have : Set.Ioi 0 ⊆ {c : ℝ | 0 ≤ x ⬝ᵥ matrix f *ᵥ x + c * (matrix f).trace} := fun c k => by
    obtain ⟨P, e⟩ := exists_near (posSemidef_vecMulVec_self_star x) k
    simpa [eval_eq_trace h, e, mul_add, mul_vecMulVec, dotProduct_comm] using P.eval_nonneg p
  simpa using closure_minimal this (isClosed_le (by fun_prop) (by fun_prop)) (a := 0) (by simp)

end GaussianFoundations.Points.Construction
