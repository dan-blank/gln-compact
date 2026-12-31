import GaussianModel.Foundations.Laurent.Dirichlet.Fourier
import GaussianModel.Foundations.Laurent.Clifford.IrreducibleRepresentations
import GaussianModel.Foundations.Laurent.GaloisGroup.CompactGroups

namespace GaussianFoundations.Laurent.Poisson
open MeasureTheory Matrix Dirichlet
open scoped Matrix.Norms.L2Operator Kronecker BoundedContinuousFunction
variable {G m n : Type} [Group G] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

@[simps] def tensor (σ : G →* Matrix m m ℂ) (τ : G →* Matrix n n ℂ) : G →* Matrix (m × n) (m × n) ℂ where
  toFun g := σ g ⊗ₖ τ g
  map_one' := by simp
  map_mul' := by simp [mul_kronecker_mul]

variable [TopologicalSpace G]

theorem continuous_tensor {σ : G →* Matrix m m ℂ} {τ : G →* Matrix n n ℂ} (c : Continuous σ) (d : Continuous τ) : Continuous (tensor σ τ) :=
  continuous_matrix fun _ _ => (c.matrix_elem ..).mul (d.matrix_elem ..)

variable [MeasurableSpace G] [CGroup G] {μ ν : Measure G}

theorem integrable [IsFiniteMeasure μ] {E : Type} [NormedAddCommGroup E] {f : G → E} (c : Continuous f := by fun_prop) : Integrable f μ :=
  c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_entry [IsFiniteMeasure μ] {f : G → Matrix m m ℂ} (c : Continuous f) (i k) : (∫ g, f g ∂μ) i k = ∫ g, f g i k ∂μ :=
  ((entryLinearMap ℂ ℂ i k).toContinuousLinearMap.integral_comp_comm (integrable c)).symm

theorem mean_trace {σ : G →* Matrix m m ℂ} (c : Continuous σ) : ∃ a : ℕ, ∫ g, (σ g).trace ∂haarLaw G = a := by
  have l g : σ g * ∫ h, σ h ∂haarLaw G = ∫ h, σ h ∂haarLaw G := by
    rw [← integral_const_mul_of_integrable (integrable c)]; simpa using integral_mul_left_eq_self (μ := haarLaw G) σ g
  have i : IsIdempotentElem (∫ h, σ h ∂haarLaw G) := by rw [IsIdempotentElem, ← integral_mul_const_of_integrable (integrable c)]; simp [l]
  refine ⟨_, .trans ?_ ((trace_toLin'_eq _).symm.trans (LinearMap.IsIdempotentElem.isProj_range _ (i.map toLinAlgEquiv')).trace)⟩
  simp only [trace, diag, integral_entry c]
  exact integral_finsetSum _ fun _ _ => integrable (c.matrix_elem ..)

theorem mean_sq (ρ : Irrep G) : ∫ g, (ρ.hom g).trace * (ρ.hom g⁻¹).trace ∂haarLaw G = 1 := by
  have c := ρ.continuous
  have z : (ρ.dim : ℂ) ≠ 0 := mod_cast ρ.dim_pos.ne'
  have key i k : ∫ g, ρ.hom g i i * ρ.hom g⁻¹ k k ∂haarLaw G = if i = k then (ρ.dim : ℂ)⁻¹ else 0 := by
    have d : Continuous fun g => ρ.hom g * single i k 1 * ρ.hom g⁻¹ := by fun_prop
    obtain ⟨a, e⟩ := ρ.schur (∫ g, ρ.hom g * single i k 1 * ρ.hom g⁻¹ ∂haarLaw G) fun h => by
      rw [commute_iff_eq, ← integral_mul_const_of_integrable (integrable d), ← integral_const_mul_of_integrable (integrable d),
        ← integral_mul_left_eq_self _ h]
      simp [mul_assoc, show ρ.hom h⁻¹ * ρ.hom h = 1 by simp [← map_mul]]
    have t := (traceLinearMap _ ℂ ℂ).toContinuousLinearMap.integral_comp_comm (integrable (μ := haarLaw G) d)
    simp only [e, LinearMap.coe_toContinuousLinearMap', traceLinearMap_apply, trace_mul_cycle _ (single i k _), ← map_mul] at t
    refine .trans (by simp [mul_apply, single, ite_and]) ((integral_entry (μ := haarLaw G) d i k).symm.trans ?_)
    rw [e]; split_ifs with h
    · subst h; simpa using eq_inv_of_mul_eq_one_left (b := (ρ.dim : ℂ)) (a := a) (by simpa using t.symm)
    · simp [h]
  simp only [trace, diag, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [integral_finsetSum _ fun _ _ => integrable]
  simp [key, Fintype.sum_prod_type, z]

end GaussianFoundations.Laurent.Poisson
