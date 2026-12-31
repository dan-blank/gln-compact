import GaussianModel.SteinbergRankThree.ArithmeticGroup.InvariantMean
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Modulus
import GaussianModel.SteinbergRankThree.ArithmeticGroup.HoweMoore.RootGroupsMautner
import GaussianModel.SteinbergRankThree.ArithmeticGroup.HoweMoore.WeakPairing

noncomputable section

namespace SteinbergRankThree.Howe

open Filter Topology MeasureTheory Γ
open scoped MatrixGroups

variable [Datum] {C : ℝ} {f F ψ : AllPlacesGroup₂ → ℝ}

scoped instance : (volume : Measure AllPlacesGroup₂).IsHaarMeasure := inferInstanceAs (volume.prod volume : Measure AllPlacesGroup₂).IsHaarMeasure
scoped instance : (volume : Measure AllPlacesGroup₂).IsMulRightInvariant := inferInstanceAs (volume.prod volume : Measure AllPlacesGroup₂).IsMulRightInvariant

theorem domain_spec : MeasurableSet domain ∧ IsCompact (closure domain) ∧ ∀ x, ∃! γ, diag γ * x ∈ domain := exists_domain.choose_spec

theorem volume_domain : volume domain ≠ ⊤ := ne_top_of_le_ne_top domain_spec.2.1.measure_ne_top (measure_mono subset_closure)

theorem Bdd.exists_test (b : Bdd C F) : ∃ ψ : AllPlacesGroup₂ → ℝ, Integrable ψ ∧ ∀ f : AllPlacesGroup₂ → ℝ, ∫ x, f x * ψ x = ∫ x, f x * F x ∂prob := by
  have := isFiniteMeasure_restrict.2 volume_domain
  refine ⟨_, (integrable_indicator_iff domain_spec.1).2 (b.integrable.const_mul (volume domain)⁻¹.toReal), fun f => ?_⟩
  simp only [← Set.indicator_mul_right, integral_indicator domain_spec.1, fun x => mul_left_comm (f x), integral_const_mul, prob,
    integral_smul_measure, smul_eq_mul]

def shift (p : Periodic f) (b : Bdd C f) : GroupSeminorm AllPlacesGroup₂ :=
  have e u v : ∫ x, |f (x * (u * v)) - f (x * u)| ∂prob = ∫ x, |f (x * v) - f x| ∂prob := by
    simpa only [mul_assoc] using Periodic.integral_mul_right (f := fun x => |f (x * v) - f x|) (fun γ x => by simp only [mul_assoc, p γ]) u
  { toFun a := ∫ x, |f (x * a) - f x| ∂prob
    map_one' := by simp
    inv' a := by rw [← e a a⁻¹]; simp only [mul_inv_cancel, mul_one, abs_sub_comm]
    mul_le' u v := by
      have i a := (b.comp (measurable_mul_const a)).integrable (μ := prob)
      rw [← e u v, add_comm]
      exact (integral_mono ((i _).sub b.integrable).abs (((i _).sub (i u)).abs.add ((i u).sub b.integrable).abs) fun x => abs_sub_le ..).trans_eq
        (integral_add' ((i _).sub (i u)).abs ((i u).sub b.integrable).abs) }

theorem shift_apply (p : Periodic f) (b : Bdd C f) (a) : shift p b a = ∫ x, |f (x * a) - f x| ∂prob := rfl

theorem tendsto_shift (p : Periodic f) (b : Bdd C f) : Tendsto (shift p b) (𝓝 1) (𝓝 0) := by
  have := (b.tendsto_right (μ := volume) domain_spec.1 domain_spec.2.1).const_mul (volume domain)⁻¹.toReal
  rw [mul_zero] at this
  exact this.congr fun a => (integral_smul_measure ..).symm

def Limit (l : Filter AllPlacesGroup₂) (f F : AllPlacesGroup₂ → ℝ) : Prop := ∀ ψ : AllPlacesGroup₂ → ℝ, Integrable ψ → Tendsto (fun a => ∫ x, f (x * a) * ψ x) l (𝓝 (∫ x, F x * ψ x))

theorem Limit.fixed {l} [NeBot l] (w : Limit l f F) (p : Periodic f) (b : Bdd C f) (B : Bdd C F) {v : AllPlacesGroup₂ → AllPlacesGroup₂} {u} (s : Tendsto v l (𝓝 1))
    (t : Tendsto (fun a => a * v a * a⁻¹) l (𝓝 u)) : (fun x => F (x * u)) =ᵐ[prob] F := by
  have B' := B.comp (measurable_mul_const u)
  have b' a := b.comp (measurable_mul_const a)
  have d : Bdd (C + C) fun x => F (x * u) - F x := ⟨B'.meas.sub B.meas, fun x => norm_sub_le_of_le (E := ℝ) (B.le _) (B.le _)⟩
  obtain ⟨ψ, i, e⟩ := d.exists_test
  have k := (weak_translate b' w t i).dist (w ψ i)
  simp only [e] at k
  have := le_of_tendsto_of_tendsto' k (((tendsto_shift p b).comp s).const_mul (C + C)) fun a => by
    simp only [fun x => mul_comm (f x)]
    refine (d.dist_le ((b' a).comp (measurable_mul_const _)).integrable (b' a).integrable).trans_eq (congrArg _ ?_)
    simpa only [mul_assoc, inv_mul_cancel, mul_one, Function.comp, shift_apply] using
      Periodic.integral_mul_right (f := fun x => |f (x * v a) - f x|) (fun γ x => by simp only [mul_assoc, p γ]) a
  rw [mul_zero, dist_le_zero, ← sub_eq_zero, ← integral_sub (B'.mul d.integrable) (B.mul d.integrable)] at this
  simp only [← sub_mul] at this
  exact ((integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _) (d.mul d.integrable)).1 this).mono fun x h => sub_eq_zero.1 (mul_self_eq_zero.1 h)

end SteinbergRankThree.Howe
