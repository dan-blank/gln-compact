import GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.HilbertPolynomialJets
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open Finset Polynomial Complex ComplexConjugate

variable {r : ℕ}

def charge (r : ℕ) (p : ℂ[X]) : CentralCharge r := ∑ k : Fin (r + 1), p.coeff k • ofRealCLM.comp (.proj k)

theorem centralCharge_apply (p) (v : Jet r) : charge r p v = ∑ k : Fin (r + 1), p.coeff k * v k := by simp [charge]

theorem step_centralCharge (γ p) : step 0 γ (charge r p) = charge r (p * (X + C γ)) := by
  ext1 v
  simp only [step_apply, quot_zero, centralCharge_apply, mul_add, coeff_add, add_mul, sum_add_distrib, coeff_mul_C, mul_sum]
  refine congrArg₂ _ ?_ (sum_congr rfl fun _ _ => by ring)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]; simp [der_apply]; rfl

variable (r) in
theorem exists_separate : ∃ c > 0, ∀ v : Jet r, ∃ k ≤ r, c * ‖v‖ ≤ ‖charge r ((X + C (-I)) ^ k) v‖ := by
  obtain ⟨c, p, h⟩ := exists_apart (isCompact_sphere (0 : Jet r) 1) (fun (k : Fin (r + 1)) v => ‖charge r ((X + C (-I)) ^ k.1) v‖) (fun _ => by fun_prop) fun v m => by
    by_contra! z
    refine ne_zero_of_mem_unit_sphere ⟨v, m⟩ (funext fun k => WellFoundedLT.induction (motive := (v · = 0)) k fun k ih => ?_)
    specialize z k
    rw [centralCharge_apply, Fintype.sum_eq_single k fun j n => ?_, coeff_X_add_C_pow] at z
    · simpa using z
    · rw [coeff_X_add_C_pow]; exact n.lt_or_gt.elim (by simp [ih j ·]) (by simp [Nat.choose_eq_zero_of_lt ·])
  refine ⟨c, p, fun v => ?_⟩
  obtain rfl | n := eq_or_ne v 0; exact ⟨0, by simp⟩
  obtain ⟨k, l⟩ := h (‖v‖⁻¹ • v) (by simp [norm_smul, n])
  rw [map_smul, abs_norm, norm_smul, norm_inv, norm_norm] at l
  exact ⟨k, by omega, ((lt_inv_mul_iff₀' (norm_pos_iff.2 n)).1 l).le⟩

structure Roots where
  γ : ℕ → unitInterval → ℂ
  continuous (l) : Continuous (γ l)
  ne (l t) : γ l t ≠ 0
  im (l t) : (γ l t).im ≤ 0
  zero (l) : γ l 0 = -I
  one (l) : (γ l 1).im = 0

def Roots.poly (R : Roots) (l : ℕ) (t : unitInterval) : ℂ[X] := ∏ k ∈ range l, (X + C (R.γ k t))

theorem Roots.poly_zero (R : Roots) (l) : R.poly l 0 = (X + C (-I)) ^ l := by simp [poly, R.zero]

theorem Roots.succ (R : Roots) (l t) : charge r (R.poly (l + 1) t) = step 0 (R.γ l t) (charge r (R.poly l t)) := by rw [step_centralCharge, poly, prod_range_succ]; rfl

theorem continuous_step {Y : Type*} [TopologicalSpace Y] {η : Y → ℝ} {γ : Y → ℂ} {z : Y → CentralCharge r} (a : Continuous η) (b : Continuous γ) (c : Continuous z) :
    Continuous fun y => step (η y) (γ y) (z y) := (c.clm_comp (continuous_quot.comp a)).add (b.smul c)

theorem Roots.continuous_centralCharge (R : Roots) (l) : Continuous fun t => charge r (R.poly l t) := by
  induction l with
  | zero => exact continuous_const (y := charge r 1)
  | succ l ih => simpa only [R.succ] using continuous_step continuous_const (R.continuous l) ih

end FormsAsCovers.Hall.Angles.Regular
