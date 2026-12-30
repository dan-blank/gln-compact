module
public import AbcConjecture.NumberFields.Vojta.SmallRelationDescent.Statement
public import Mathlib

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Slow
open NumberField Height Module AbcVojtaHyperbolicity

variable {F : Type} [Field F] [NumberField F]

theorem sum_log_add_sum_log_eq_zero (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have hv : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have hprod := NumberField.prod_abs_eq_one hψ
  rw [hfin] at hprod
  have h := congrArg Real.log hprod
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hv v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (hv v) _).ne'

end AbcNumberFields.V.Slow
