import AbelianVarieties.PadicPeriodBound.GradedLattices.CuspedLatticeOperators
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.Stabiliser
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.AtPlaces
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Laws
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitInequality.Operators

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms Setup Arena HeightLimitLattices.Ca Tower.Sight
namespace Ca

section
variable {G : Type} [Fintype G] {h h' : ℝ} {t t' : Matrix G G ℂ}
theorem left_iff (d : DecidableEq G) : t' * t = 1 ↔ ∀ v, t' *ᵥ (t *ᵥ v) = v := by
  refine ⟨fun e v => by rw [mulVec_mulVec, e, one_mulVec], fun e => ?_⟩
  ext a b
  have := congrFun (e (Pi.single b 1)) a
  rwa [mulVec_mulVec, mulVec_single_one, Matrix.col_apply, Pi.single_apply, ← Matrix.one_apply] at this
def IsTwoSidedBounded (h : ℝ) (t : Matrix G G ℂ) : Prop := CBdOn h t 0 ∧ ∃ t', (∀ v, t' *ᵥ (t *ᵥ v) = v) ∧ CBdOn h t' 0
theorem IsTwoSidedBounded.mono (a : IsTwoSidedBounded h t) (l : h ≤ h') : IsTwoSidedBounded h' t :=
  ⟨Ops.complexBoundedOn_mono a.1 l, a.2.imp fun _ b => ⟨b.1, Ops.complexBoundedOn_mono b.2 l⟩⟩
theorem bounded_iff_norm_mulVec_le : CBdOn h t 0 ↔ ∀ v, ‖WithLp.toLp 2 (t *ᵥ v)‖ ≤ Real.exp h * ‖WithLp.toLp 2 v‖ := by
  refine forall_congr' fun v => ?_
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← Real.exp_nat_mul]
  simp
theorem IsTwoSidedBounded.near (a : IsTwoSidedBounded h t) (b : CBdOn h' (t' - t) 0) (h0 : 0 ≤ h) (l : h + h' ≤ -1) : IsTwoSidedBounded (h + 1) t' := by
  classical
  obtain ⟨a, u, e, a'⟩ := a
  rw [bounded_iff_norm_mulVec_le] at a a' b
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have p := Real.exp_pos h
  have k : ∀ v, WithLp.toLp 2 (t' *ᵥ v) = WithLp.toLp 2 (t *ᵥ v) + WithLp.toLp 2 ((t' - t) *ᵥ v) := fun v => by
    rw [← WithLp.toLp_add, sub_mulVec, add_sub_cancel]
  have s : Real.exp h * Real.exp h' ≤ 1 / 2 := by
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.2 l).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos e2
  have lo : ∀ v, ‖WithLp.toLp 2 v‖ ≤ Real.exp (h + 1) * ‖WithLp.toLp 2 (t' *ᵥ v)‖ := fun v => by
    have x := a' (t *ᵥ v)
    have y := norm_sub_le (WithLp.toLp 2 (t' *ᵥ v)) (WithLp.toLp 2 ((t' - t) *ᵥ v))
    rw [← eq_sub_of_add_eq (k v).symm] at y
    rw [e] at x
    have z := mul_le_mul_of_nonneg_left (y.trans (add_le_add le_rfl (b v))) p.le
    have w := mul_le_mul_of_nonneg_right s (norm_nonneg (WithLp.toLp 2 v))
    have w' := mul_le_mul_of_nonneg_right e2 (mul_nonneg p.le (norm_nonneg (WithLp.toLp 2 (t' *ᵥ v))))
    rw [Real.exp_add]
    nlinarith
  have un : IsUnit t' := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero t'.mulVecLin).2 fun v z => by
    have := lo v
    rw [show t' *ᵥ v = 0 from z] at this
    simpa using this)
  obtain ⟨w, rfl⟩ := un
  refine ⟨bounded_iff_norm_mulVec_le.2 fun v => ?_, w⁻¹.1, (left_iff _).1 w.inv_mul, bounded_iff_norm_mulVec_le.2 fun v => ?_⟩
  · rw [k, Real.exp_add]
    refine (norm_add_le _ _).trans ((add_le_add (a v) (b v)).trans ?_)
    have : Real.exp h' ≤ Real.exp h := Real.exp_le_exp.2 (by linarith)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  · have := lo (w⁻¹.1 *ᵥ v)
    rwa [mulVec_mulVec, w.mul_inv, one_mulVec] at this
theorem IsTwoSidedBounded.inv (a : IsTwoSidedBounded h t) (e : ∀ v, t *ᵥ (t' *ᵥ v) = v) : IsTwoSidedBounded h t' := by
  obtain ⟨a, u, e', a'⟩ := a
  refine ⟨fun v z => ?_, t, e, a⟩
  rw [← e' (t' *ᵥ v), e]
  exact a' v z
end
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {Ar : Arena A S}
variable {V : Ar.Sight} {Lk : Ar.Lk V}
end Ca
end PeriodBoundGradedLattices
