import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Group

namespace SteinbergRankThree.SL3

open Filter Topology Subgroup
open Matrix.SpecialLinearGroup
open scoped MatrixGroups commutatorElement

section
variable {K : Type*} [Field K] {i j k : Fin 3}

theorem mul_transvection_apply (h : i ≠ j) (c : K) (g : SL(3, K)) (r s) :
    (g * transvection h c).1 r s = g.1 r s + if s = j then c * g.1 r i else 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  obtain rfl | e := eq_or_ne s j <;> simp [transvection, *]

theorem transvection_apply (h : i ≠ j) (c : K) (r s) : (transvection h c).1 r s = (if r = s then 1 else 0) + if i = r ∧ j = s then c else 0 := rfl

theorem commutator_transvection (p : i ≠ j) (q : j ≠ k) (h : i ≠ k) (a b : K) : ⁅transvection p a, transvection q b⁆ = transvection h (a * b) := by
  ext r s
  simp only [commutatorElement_def, transvection_inv, mul_transvection_apply, transvection_apply]
  grind

theorem eq_top_of_transvection {N : Subgroup SL(3, K)} (h : ∀ i j (p : i ≠ j) c, transvection p c ∈ N) : N = ⊤ := by
  refine eq_top_iff.2 fun g _ => diagonal_transvection_induction' (· ∈ N) g (fun i j p a n => ?_) h fun _ _ => mul_mem
  have : diag2n p a n = transvection p.symm (a⁻¹ - 1) * transvection p 1 * transvection p.symm (a - 1) * transvection p (-a⁻¹) := by
    ext r s
    simp only [diag2n_coe, Matrix.diagonal_apply, mul_transvection_apply, transvection_apply]
    grind
  rw [this]; exact mul_mem (mul_mem (mul_mem (h ..) (h ..)) (h ..)) (h ..)

theorem commutator_eq_top : commutator SL(3, K) = ⊤ := eq_top_of_transvection fun i k h c => by
  obtain ⟨j, p, q⟩ := (by decide : ∀ i k : Fin 3, ∃ j, i ≠ j ∧ j ≠ k) i k
  rw [← mul_one c, ← commutator_transvection p q]; exact commutator_mem_commutator trivial trivial

variable {N : Subgroup SL(3, K)} [n : N.Normal]

end

variable {K : Type*} [NontriviallyNormedField K]

theorem exists_bound {C : Set SL(3, K)} (h : IsCompact C) (i j) : ∃ r, ∀ g ∈ C, ‖g.1 i j‖ ≤ r :=
  h.exists_bound_of_continuousOn (continuous_subtype_val.matrix_elem i j).continuousOn

instance instNoncompactSpaceSpecialLinearGroupFinOfNatNat : NoncompactSpace SL(3, K) := ⟨fun h => by
  obtain ⟨r, h⟩ := exists_bound h 0 1
  obtain ⟨c, l⟩ := NormedField.exists_lt_norm K r
  exact l.not_ge (by simpa [transvection_apply] using h (transvection zero_ne_one c) trivial)⟩

end SteinbergRankThree.SL3
