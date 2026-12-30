import AbcConjecture.NumberFields.Torelli.Curve.Plane.LogDerivative

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem Plane_circle_sum {ι : Type*} (S : Finset ι) (P : ι → ℂ → ℂ) {s : ℝ} (hs : 0 ≤ s)
    (hP : ∀ i ∈ S, ContinuousOn (P i) (sphere c s)) :
    (∮ z in C(c, s), ∑ i ∈ S, P i z) = ∑ i ∈ S, ∮ z in C(c, s), P i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    have hS : ∀ i ∈ S, ContinuousOn (P i) (sphere c s) := fun i hi => hP i (Finset.mem_insert_of_mem hi)
    rw [circleIntegral.integral_add ((hP a (Finset.mem_insert_self a S)).circleIntegrable hs)
      ((continuousOn_finset_sum S hS).circleIntegrable hs), ih hS]

theorem circleIntegral_eq_sum_planeResidue {s : ℝ} (hs : 0 < s) (T : Finset ℂ) (hT : ↑T ⊆ ball c s)
    (hm : ∀ u ∈ T, MeromorphicAt f u) (h : AnalyticOnNhd ℂ f (closedBall c s \ T)) :
    (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, s), f z = ∑ u ∈ T, planeResidue f u := by
  classical
  have H : ∀ u, ∃ (r : ℂ) (F hh : ℂ → ℂ), u ∈ T →
      DifferentiableOn ℂ F {u}ᶜ ∧ AnalyticAt ℂ hh u ∧ f =ᶠ[𝓝[≠] u] PlaneLaurentForm u r F hh := by
    intro u
    by_cases hu : u ∈ T
    · obtain ⟨r, F, hh, h1, h2, h3⟩ := Plane_laurent (hm u hu)
      exact ⟨r, F, hh, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, 0, fun h' => absurd h' hu⟩
  choose r F hh hH using H
  set P : ℂ → ℂ → ℂ := fun u z => r u * (z - u)⁻¹ + deriv (F u) z with hPdef
  have hres : ∀ u ∈ T, planeResidue f u = r u := fun u hu =>
    planeResidue_eq_of_eventuallyEq_laurentForm (hH u hu).1 (hH u hu).2.1 (hH u hu).2.2
  have hPa : ∀ u ∈ T, ∀ z, z ≠ u → AnalyticAt ℂ (P u) z := fun u hu z hz => by
    have := ((analyticAt_const (v := r u)).mul ((analyticAt_id.sub (analyticAt_const (v := u))).inv
      (sub_ne_zero.2 hz))).add (analyticOnNhd_deriv_compl_singleton (hH u hu).1 z hz)
    exact this
  have hSa : ∀ S : Finset ℂ, S ⊆ T → ∀ z, z ∉ S → AnalyticAt ℂ (fun w => ∑ v ∈ S, P v w) z :=
    fun S hS z hz => Finset.analyticAt_fun_sum S fun v hv => hPa v (hS hv) z fun h' => hz (h' ▸ hv)
  set gg : ℂ → ℂ := fun z => f z - ∑ u ∈ T, P u z with hgg
  set A : ℂ → ℂ → ℂ := fun u z => hh u z - ∑ v ∈ T.erase u, P v z with hA
  set gt : ℂ → ℂ := fun z => if z ∈ T then A z z else gg z with hgt
  have hdiff : ∀ z ∈ closedBall c s, DifferentiableAt ℂ gt z := by
    intro z hz
    by_cases hzT : z ∈ T
    · have hev : gt =ᶠ[𝓝 z] A z := by
        have h1 : ∀ᶠ w in 𝓝 z, w ∉ T.erase z :=
          (T.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [h1, eventually_nhdsWithin_iff.1 (hH z hzT).2.2] with w hw1 hw2
        by_cases hwz : w = z
        · subst hwz; simp [gt, hzT]
        · have hwT : w ∉ T := fun hwT => hw1 (Finset.mem_erase.2 ⟨hwz, hwT⟩)
          simp only [gt, hwT, if_false, gg, A]
          rw [hw2 hwz, ← Finset.add_sum_erase T (fun v => P v w) hzT]
          simp only [PlaneLaurentForm, P]
          ring
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((hH z hzT).2.1.sub (hSa (T.erase z) (Finset.erase_subset z T) z (by simp))).differentiableAt
    · have hev : gt =ᶠ[𝓝 z] gg := by
        filter_upwards [T.finite_toSet.isClosed.isOpen_compl.mem_nhds hzT] with w hw
        have hw' : w ∉ T := hw
        simp [gt, hw']
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((h z ⟨hz, hzT⟩).sub (hSa T subset_rfl z hzT)).differentiableAt
  have hsphT : ∀ z ∈ sphere c s, z ∉ T := fun z hz hzT => by
    have := hT hzT; rw [mem_ball] at this; rw [mem_sphere] at hz; linarith
  have h0 : (∮ z in C(c, s), gt z) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable hs.le countable_empty
      (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
      (fun z hz => hdiff z (ball_subset_closedBall hz.1))
  have h0' : (∮ z in C(c, s), gg z) = 0 := by
    rw [← h0]
    exact circleIntegral.integral_congr hs.le fun z hz => by simp [gt, hsphT z hz]
  have hsumc : ContinuousOn (fun z => ∑ u ∈ T, P u z) (sphere c s) := fun z hz =>
    (hSa T subset_rfl z (hsphT z hz)).continuousAt.continuousWithinAt
  have hggc : ContinuousOn gg (sphere c s) := fun z hz =>
    ((h z ⟨sphere_subset_closedBall hz, hsphT z hz⟩).continuousAt.sub
      (hSa T subset_rfl z (hsphT z hz)).continuousAt).continuousWithinAt
  have hPc : ∀ u ∈ T, ContinuousOn (P u) (sphere c s) := fun u hu z hz =>
    (hPa u hu z fun h' => hsphT z hz (h' ▸ hu)).continuousAt.continuousWithinAt
  have hf : (fun z => f z) = fun z => gg z + ∑ u ∈ T, P u z := by
    funext z; simp only [gg]; ring
  rw [hf, circleIntegral.integral_add (hggc.circleIntegrable hs.le) (hsumc.circleIntegrable hs.le), h0',
    Plane_circle_sum T P hs.le hPc, zero_add]
  rw [Finset.sum_congr rfl fun u hu => Plane_circle_polar (hT hu) (hH u hu).1,
    Finset.sum_congr rfl fun u hu => hres u hu, ← Finset.mul_sum]
  have : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

end AbcNumberFields.Torelli
