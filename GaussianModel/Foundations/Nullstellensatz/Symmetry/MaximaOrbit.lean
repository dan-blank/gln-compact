import GaussianModel.Foundations.Nullstellensatz.Symmetry.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Symmetry
open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (M : MatrixGroup G) (μ : Measure G) {β : ℝ} {ξ : M.E}

def gaussianOrbitIntegral (β : ℝ) (ξ : M.E) : ℝ := ∫ g, exp (-β * ‖ξ - M g‖ ^ 2) ∂μ

theorem peak (m : ξ - 1 ∈ M.normal) (l : 4 * M.κ * ‖ξ - 1‖ ≤ 1) (g) : ‖ξ - 1‖ ^ 2 + ‖M g - 1‖ ^ 2 / 2 ≤ ‖ξ - M g‖ ^ 2 := by
  rw [← sub_sub_sub_cancel_right ξ (M g) 1, norm_sub_sq_real (ξ - 1)]
  linear_combination 2 * (le_abs_self _).trans (M.normal_le m g) + ‖M g - 1‖ ^ 2 / 2 * l

variable [IsTopologicalGroup G] [BorelSpace G]

variable [CompactSpace G] [IsProbabilityMeasure μ]

variable [SecondCountableTopology G]

variable [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]

theorem eventually_near {δ : ℝ} (p : 0 < δ) : ∀ᶠ β in atTop, ∀ ξ, gaussianOrbitIntegral M μ β 1 ≤ gaussianOrbitIntegral M μ β ξ →
    ∃ η h, η - 1 ∈ M.normal ∧ ‖η - 1‖ ≤ δ ∧ η * M h = ξ := by
  let U := {g | ‖1 - M g‖ ^ 2 < δ ^ 2 / 2}
  have o : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have u : 0 < μ.real U := ENNReal.toReal_pos (o.measure_ne_zero μ ⟨1, by simp [U, p]⟩) (by simp)
  filter_upwards [eventually_ge_atTop 0, (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (r := δ ^ 2 / 2) (by positivity))).eventually_lt_const u]
    with β b (e : exp (-(β * _)) < _) ξ l
  obtain ⟨h, n⟩ := M.exists_nearest ξ
  refine ⟨ξ * M h⁻¹, h, (mul_inv_cancel h ▸ n.mul h⁻¹).mem_normal, ?_, by simp [mul_assoc]⟩
  rw [← M.mul_inv h, ← sub_mul, M.norm_mul_right]; by_contra! k
  have up : gaussianOrbitIntegral M μ β ξ ≤ ∫ _, exp (-(β * δ ^ 2)) ∂μ :=
    integral_mono (Observable.integrable .of_continuous _) (integrable_const _) fun g => by simp only [neg_mul]; gcongr; exact k.le.trans (n g)
  have i : Integrable (fun g => exp (-β * ‖1 - M g‖ ^ 2)) μ := Observable.integrable .of_continuous _
  have down := (setIntegral_ge_of_const_le_real (c := exp (-(β * (δ ^ 2 / 2)))) o.measurableSet (by simp)
    (fun g m => by simp only [neg_mul]; gcongr; exact le_of_lt m) i.integrableOn).trans (setIntegral_le_integral i (.of_forall fun _ => exp_nonneg _))
  refine ((mul_lt_mul_of_pos_left e (exp_pos _)).trans_le (down.trans (l.trans up))).ne ?_
  simp [← exp_add]; ring

end GaussianFoundations.Nullstellensatz.Symmetry
