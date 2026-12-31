import GaussianModel.Foundations.Laurent.Dirichlet.Riesz
import GaussianModel.Foundations.Laurent.Clifford.Defs

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology MeasureTheory Matrix

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {ν : Measure G} (ρ : Irrep G)

@[local fun_prop] theorem continuous_rep {G : Type} [Group G] [TopologicalSpace G] (ρ : Irrep G) : Continuous ρ.hom := ρ.continuous

def fourier (ν : Measure G) : ℂ := ∫ x, (ρ.hom x).trace / ρ.dim ∂ν

namespace Central
variable (h : Central ν)
include h

theorem integrable {E : Type} [NormedAddCommGroup E] {f : G → E} (c : Continuous f := by fun_prop) : Integrable f ν :=
  have := h.1; c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem continuous {f : G → ℝ} (c : Continuous f) : Continuous fun g => ∫ x, f (x * g) ∂ν := by
  have := h.1
  simpa using continuous_parametric_integral_of_continuous (μ := ν) (f := fun g x => f (x * g)) (by fun_prop) isCompact_univ

theorem schur (M) : ∫ x, (M * ρ.hom x).trace ∂ν = fourier ρ ν * M.trace := by
  let A := Matrix.of fun i j => ∫ x, ρ.hom x i j ∂ν
  have e (M) : ∫ x, (M * ρ.hom x).trace ∂ν = (M * A).trace := by
    have k (i j) := (h.integrable (ρ.continuous.matrix_elem j i)).const_mul (M i j)
    simp only [trace, diag, Matrix.mul_apply]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => k i j]
    simp only [integral_finsetSum _ fun j _ => k _ j, integral_const_mul]; rfl
  obtain ⟨c, k⟩ := ρ.schur A fun g => ext_iff_trace_mul_left.2 fun M => by
    rw [← mul_assoc, ← mul_assoc, trace_mul_cycle, ← e, ← e]
    conv_lhs => rw [← h.conj g, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
    congr! 2 with x
    rw [← trace_mul_cycle]; simp only [mul_assoc, ← map_mul]; simp
  have := ρ.dim_pos.ne'
  have one := e 1
  simp only [one_mul] at one
  simp [fourier, integral_div, e, one, k, this]

theorem norm_le : ‖fourier ρ ν‖ ≤ 1 := by
  have := h.1
  refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun x => ?_)).trans (by simp)
  rw [norm_div]
  exact div_le_one_of_le₀ ((norm_sum_le_of_le _ fun i _ => entry_norm_bound_of_unitary
    (mem_unitaryGroup_iff.2 (by rw [ρ.star_eq, ← map_mul]; simp)) i i).trans (by simp)) (by simp)

end Central

end GaussianFoundations.Laurent.Dirichlet
