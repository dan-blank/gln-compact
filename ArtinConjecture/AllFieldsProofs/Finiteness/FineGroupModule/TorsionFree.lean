import ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
import ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.NeatLatticeStabilisers
import ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh.Par

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

omit [Fact p.Prime] in
theorem free_pow {Q : ℕ} {F : Type} [CommMonoid F] (free : ∀ a : F, (a ^ Q) ^ p = 1 → a ^ Q = 1) {a : F} {m : ℕ}
    (h : (a ^ Q) ^ p ^ m = 1) : a ^ Q = 1 := by
  induction m generalizing a with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    have e : ((a ^ p ^ m) ^ Q) ^ p = (a ^ Q) ^ p ^ (m + 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have := free (a ^ p ^ m) (e.trans h)
    calc (a ^ Q) ^ p ^ m = (a ^ p ^ m) ^ Q := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = 1 := this

omit [Fact p.Prime] in
theorem eq_one_of_unitri {F : Type} [Field F] [CharZero F] {A : Matrix (Fin n) (Fin n) F} (tri : A.BlockTriangular id)
    (d : ∀ i, A i i = 1) {k : ℕ} (hk : A ^ k = 1) (k0 : k ≠ 0) : A = 1 := by
  have U (j : ℕ) : (A ^ j).BlockTriangular id ∧ ∀ i, (A ^ j) i i = 1 := by
    induction j with
    | zero => exact ⟨by simpa using Matrix.blockTriangular_one, fun i => by simp⟩
    | succ j ih =>
      refine ⟨by rw [pow_succ]; exact ih.1.mul tri, fun i => ?_⟩
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_eq_single i fun l hl => ?_, ih.2 i, d i, mul_one]
      rcases lt_or_gt_of_ne hl with h | h
      · exact mul_eq_zero_of_left (ih.1 h) _
      · exact mul_eq_zero_of_right _ (tri h)
  have un : IsUnit (∑ j ∈ Finset.range k, A ^ j) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp only [Matrix.sum_apply, fun j i => (U j).2 i, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact IsUnit.prod_univ_iff.2 fun _ => (Nat.cast_ne_zero.2 k0).isUnit
    · exact fun i j l => (Matrix.sum_apply ..).trans (Finset.sum_eq_zero fun j _ => (U j).1 l)
  exact sub_eq_zero.1 ((un.mul_right_eq_zero).1 ((geom_sum_mul A k).trans (by rw [hk, sub_self])))

end ArtinAllFieldsProofs.FineGroupModule
