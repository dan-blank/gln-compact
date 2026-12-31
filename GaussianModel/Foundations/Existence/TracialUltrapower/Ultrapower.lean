import GaussianModel.Foundations.Existence.TracialUltrapower.Limit
import GaussianModel.Foundations.Existence.VonNeumannAlgebra.PartialTrace
import GaussianModel.Foundations.Existence.TracialUltrapower.TraceAlgebra

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology BoundedContinuousFunction Equiv Model
open scoped CStarAlgebra

namespace Model
variable {N M : Type} [TracialVonNeumannAlgebra N] [TracialVonNeumannAlgebra M]

theorem nrm_cfc_le {y z : N} {g : ℝ → ℝ} (k : Continuous g) (l : cfc g y ≤ z) : ‖cfc (fun t => max (g t) 0) y‖₂ ≤ ‖z‖₂ := by
  have p : 0 ≤ cfc (fun t => max (g t) 0) y := cfc_nonneg (by simp)
  have e : ‖cfc (fun t => max (g t) 0) y‖₂ ^ 2 = tr (cfc (fun t => max (g t) 0) y * cfc g y) := by
    rw [nrm_sq, p.star_eq, ← cfc_mul .., ← cfc_mul ..]; exact congrArg tr (cfc_congr fun _ _ => by grind)
  have := (tr_mul_mono p l).trans ((le_abs_self _).trans (abs_tr_mul_le ..))
  nlinarith [nrm_nonneg z]

theorem exists_bounded_near {A : Type} [CStarAlgebra A] (π : A →⋆ₐ[ℂ] N) {x : N} (s : IsSelfAdjoint x) (a : A) :
    ∃ b, ‖b‖ ≤ ‖x‖ ∧ ‖x - π b‖₂ ≤ 3 * ‖x - π a‖₂ := by
  obtain ⟨b, r, l⟩ : ∃ b, IsSelfAdjoint b ∧ ‖x - π b‖₂ ≤ ‖x - π a‖₂ := by
    refine ⟨(2⁻¹ : ℂ) • (a + star a), by simp [IsSelfAdjoint, add_comm], ?_⟩
    have : x - π ((2⁻¹ : ℂ) • (a + star a)) = (2⁻¹ : ℂ) • (x - π a + star (x - π a)) := by simp [map_star, s.star_eq]; module
    grw [this, nrm_smul, nrm_add_le, nrm_star]; norm_num; linarith
  have r' := r.map π
  refine ⟨cfc (fun t => t - max (t - ‖x‖) 0 + max (-‖x‖ - t) 0) b, norm_cfc_le (by simp) fun t _ => ?_, ?_⟩
  · have := norm_nonneg x
    rw [Real.norm_eq_abs]; grind
  have h := nrm_cfc_le (y := π b) (z := π b - x) (g := (· - ‖x‖)) (by fun_prop)
    (by rw [cfc_sub .., cfc_id' ℝ (π b), cfc_const ..]; gcongr; exact s.le_algebraMap_norm_self)
  have k := nrm_cfc_le (y := π b) (z := x - π b) (g := (-‖x‖ - ·)) (by fun_prop)
    (by rw [cfc_sub .., cfc_id' ℝ (π b), cfc_const .., map_neg]; gcongr; exact s.neg_algebraMap_norm_le_self)
  rw [π.map_cfc _ b (hφ := map_continuous π), cfc_add .., cfc_sub .., cfc_id' ℝ (π b), ← sub_sub, ← sub_add]
  grw [nrm_sub_le, nrm_add_le, h, k, nrm_sub_rev (π b), l]; linarith

end Model

end GaussianFoundations.Existence
