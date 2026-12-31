import ForMathlib.Analysis.Mellin.Basic
import ForMathlib.Complex.Holomorphic.Osgood
import ForMathlib.LinearAlgebra.Rank.Basic
later_mathlib

open Complex Matrix MeasureTheory
open scoped FourierTransform Real

noncomputable section

variable {ι : Type*} [Fintype ι]

namespace TorusFourier

open UnitAddTorus

variable {F : (ι → ℝ) → ℂ}

def IsPeriodic {β : Type} (F : (ι → ℝ) → β) : Prop :=
  ∀ n : ι → ℤ, Function.Periodic F (Int.cast ∘ n)

def coeff (F : (ι → ℝ) → ℂ) (n : ι → ℤ) : ℂ :=
  ∫ t in Set.Icc (0 : ι → ℝ) 1, 𝐞 (-∑ i, n i * t i) * F t

theorem mFourier_coe (n : ι → ℤ) (t : ι → ℝ) :
    mFourier n (fun i ↦ t i) = 𝐞 (∑ i, n i * t i) := by
  simp [mFourier, Real.fourierChar_apply, mul_comm _ I, Finset.mul_sum, exp_sum, mul_assoc]

theorem isPeriodic_fourierChar (n : ι → ℤ) :
    IsPeriodic fun t : ι → ℝ ↦ (𝐞 (-∑ i, n i * t i) : ℂ) := fun m t ↦ by
  simp only [AddChar.map_neg_eq_inv, Circle.coe_inv, ← mFourier_coe]
  simp

omit [Fintype ι] in
theorem IsPeriodic.exists_eq_comp {E : Type} [Zero E] {F : (ι → ℝ) → E} (periodic : IsPeriodic F) :
    ∃ G : UnitAddTorus ι → E, F = fun t ↦ G fun i ↦ t i := by
  refine (Function.factorsThrough_iff (f := fun (t : ι → ℝ) i ↦ (t i : UnitAddCircle)) F).1
    fun x y eq ↦ ?_
  have integral (i : ι) : ∃ n : ℤ, (n : ℝ) = -x i + y i := by
    simpa [AddSubgroup.mem_zmultiples_iff] using QuotientAddGroup.eq.1 (congrFun eq i)
  choose n hn using integral
  simpa [Pi.add_def, hn] using (periodic n x).symm

section Integral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_cube_eq_integral_torus (G : UnitAddTorus ι → E) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, G (fun i ↦ t i) =
      ∫ x, G x ∂.pi fun _ ↦ AddCircle.haarAddCircle := by
  refine (setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc).symm.trans ?_
  simpa [Set.pi, volume_pi] using! (integral_preimage G 0).symm

theorem _root_.Real.integral_cube_tsum_translate [CompleteSpace E] {f : (ι → ℝ) → E}
    (hf : Integrable f) :
    ∫ x in Set.Icc (0 : ι → ℝ) 1, ∑' n : ι → ℤ, f (fun i => x i + n i) = ∫ x, f x := by
  classical
  let cube : Set (ι → ℝ) := .pi .univ fun _ => .Ico 0 1
  have measurable : MeasurableSet cube := .univ_pi fun _ => measurableSet_Ico
  have mem_iff (x : ι → ℝ) (n : ι → ℤ) : x - Int.cast ∘ n ∈ cube ↔ n = fun i => ⌊x i⌋ := by
    simp [cube, funext_iff, eq_comm (a := n _), Int.floor_eq_iff, sub_lt_iff_lt_add']
  have tiling :
      (Measure.sum fun n : ι → ℤ => (volume.restrict cube).map (· + Int.cast ∘ n)) = volume := by
    rw [← withDensity_indicator_one measurable]
    exact sum_map_add_withDensity_of_tsum_eq_one _ (measurable_one.indicator measurable)
      (by simp [Set.indicator_apply, mem_iff])
  exact (setIntegral_congr_set Measure.univ_pi_Ico_ae_eq_Icc).symm.trans
    (hf.tsum_comp_of_sum_map_eq (fun _ => measurableEmbedding_addRight _) tiling).2

end Integral

theorem coeff_comp_coe (G : UnitAddTorus ι → ℂ) :
    coeff (fun t ↦ G fun i ↦ t i) = mFourierCoeff G := funext fun n ↦ by
  simpa [coeff, mFourier_coe] using! integral_cube_eq_integral_torus fun x ↦ mFourier (-n) x * G x

theorem IsPeriodic.hasSum_coeff (periodic : IsPeriodic F) (hF : Continuous F)
    (summable : Summable (coeff F)) (t : ι → ℝ) :
    HasSum (fun n ↦ coeff F n * 𝐞 (∑ i, n i * t i)) (F t) := by
  obtain ⟨G, rfl⟩ := periodic.exists_eq_comp
  have continuous : Continuous G := (IsOpenQuotientMap.piMap fun _ ↦
    QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.1 hF
  rw [coeff_comp_coe] at summable ⊢
  simpa [mFourier_coe] using
    hasSum_mFourier_series_apply_of_summable (f := ⟨G, continuous⟩) summable fun i ↦ t i

end TorusFourier

end
