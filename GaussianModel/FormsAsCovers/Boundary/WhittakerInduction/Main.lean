import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.EarlyHalf
import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.PeriodicMeasure
import GaussianModel.AllRanks.TestFunctions.CompactSupportDense

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Grand.Test Grand.𝔸 Filter Topology Set Support MeasureTheory
open Matrix hiding vec map
variable {P : Type} {n j : ℕ} [HasField n] [Divisors P] {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {E : Type*} [Values E]
  {l l' : Multiset (P → ℝ)} {K : Set (Frame n (j + 1))} {w : Frame n (j + 1) → ℂ} {g : Test (Fin n) ℝ} {μ : Test (Fin n) ℂ}

theorem IsKernel.smul (k : IsKernel μ) (c : ℂ) : IsKernel (c • μ) :=
  ⟨k.1.smul_left (f := fun _ => c), fun t z => by simp only [Test.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul, k.2 t z, mul_zero]⟩

theorem IsKernel.exists_eq (k : IsKernel μ) {b : Test (Fin n) ℝ} (s : Selects b) :
    ∃ c : ℂ, ∀ t, reflect (transform μ) (rat t) = (c • toComplex (twist n • b)) (rat t) := by
  refine ⟨reflect (transform μ) ((twist n).1 *ᵥ rat (restrictionCoordinates n (first n))), fun r => ?_⟩
  obtain ⟨t, e⟩ : ∃ t, rat r = (twist n).1 *ᵥ rat (restrictionCoordinates n t) :=
    ⟨(restrictionCoordinates n).symm fun i => restrictionCoordinateSign n i * r i, by
      rw [twist_mulVec]; ext1; simp only [rat_apply, LinearEquiv.apply_symm_apply, map_mul, map_intCast, ← mul_assoc, restrictionCoordinateSign_mul_self, one_mul]⟩
  rw [e, Test.smul_apply, toComplex_apply, twist_apply, mulVec_mulVec, val_twistIn_mul_self, one_mulVec]
  obtain rfl | z := eq_or_ne t (first n)
  · rw [s.one.self_of_nhds]; simp
  rw [image_eq_zero_of_notMem_tsupport (mt s.eq z), reflect_apply, transform_apply]
  simpa [dotProduct_comm] using k.2 t z

namespace Measures
variable (M : Measures S late E)

variable (h : Halves S early late) (k : IsKernel μ)
include h k

theorem step (ih : M.Kills j early μ) (lt : j < frank n) (dl : ∀ u ∈ l, S.IsDiv u ∧ 0 ≤ u) (le : Under l' l) (d : ∀ u ∈ l', S.IsDiv u)
    (c : IsCompact K) (good : ∀ Λ ∈ K, Indep Λ ∧ Good early late S (j + 1) l Λ) (hw : IsWeight K w) (cg : HasCompactSupport g)
    (ind : ∀ x, adelicCoordinates n x ∈ tsupport g → ∀ Λ ∈ K, Indep (Fin.cons x Λ : Frame n (j + 2))) :
    M.ν l' (fun Λ : Frame n (j + 2) => (average μ (fun Λ => g (adelicCoordinates n (Λ 0)) • w (Fin.tail Λ)) Λ).re) = 0 := by
  have f := fits_orbit k.1 le d c good
  have ind (x) (m) : ∀ Λ ∈ orbit μ K, Indep (Fin.cons x Λ : Frame n (j + 2)) := forall_mem_image.2 fun p e => by
    simpa using (ind x m _ e.2).move ((good _ e.2).1.unslide p.1) (sameFlag_unslide _ _).span_le (zero_mem _)
  have key {μ'} (k' : IsKernel μ') {w} (hw : IsWeight K w) : M.ν l' (fun Λ => ∫ x, moved g (fun Λ => (average μ w Λ).re) x Λ * (μ' x).re) = 0 := by
    refine M.eq_zero_of_dual h f fun F rad pair => ?_
    have W := (hw.average k.1).re
    have := parts_neBot f.1
    obtain ⟨T, p, eq⟩ := pair _ W
    obtain ⟨b, sel⟩ := exists_selects n
    obtain ⟨a, e⟩ := k'.exists_eq sel
    have cm := (continuous_cols (n := n) (j := j + 1)).matrix_transpose
    have late (μ) := M.form_twisted_transform_eq_integral f cg ind h W rad eq (μ := μ)
    rw [M.integral_moved f cg ind W rad k'.1, ← neg_eq_zero, ← integral_neg]
    simp only [← neg_mul]
    rw [← late _ k'.1, p.twisted.form_congr f.1 cm (rad.continuous W.continuous_moved (f.exists_swept cg ind W)).neg
      (fun t x => congrArg (-F ·) (M.moved_rat f cg ind W t x)) late e]
    refine p.twisted.form_eq_zero f.1 cm (fun φ cφ => ((M.tendsto_early h ih lt k.1 dl le d c good hw pair sel (φ := twist n • rePart (a • φ)) ?_).congr
      fun π => Finset.sum_congr rfl fun i _ => (eq ..).symm.trans (congrArg (T · _) ?_)).limUnder_eq) _
    · refine .intro (cφ.isCompact.image (f := ((twist n).1 *ᵥ ·)) (by fun_prop)) fun y => not_imp_comm.1 fun z =>
        ⟨(twist n).1 *ᵥ y, subset_tsupport _ fun e => z ?_, by simp⟩
      simp [twist_apply, -act_apply, show φ _ = 0 from e]
    · ext y
      simp only [selected_apply, DistribSMul.toLinearMap_apply, twist_apply, Test.map_apply, along_apply, Test.smul_apply, toComplex_apply, cols,
        resMat_transpose, transpose_mul, transpose_transpose, transpose_twistIn, mulVec_mulVec, mul_assoc (twist n).1, mul_assoc (resMat n _),
        val_twistIn_mul_self, mul_one]
      rw [← mul_assoc (twist n).1, val_twistIn_mul_self, one_mul]
      simp; ring
  have i (Λ : Frame n (j + 2)) {μ'} (k' : IsKernel μ') : ∫ x, g (adelicCoordinates n (Λ 0 + comb x (Fin.tail Λ))) * (μ' x).re =
      (∫ x, g (adelicCoordinates n (Λ 0 + comb x (Fin.tail Λ))) * μ' x).re := by
    simpa using integral_re (Continuous.integrable_of_hasCompactSupport (μ := volume) (by fun_prop)
      (k'.1.mul_left (f := fun x => (g (adelicCoordinates n (Λ 0 + comb x (Fin.tail Λ))) : ℂ))))
  refine Eq.trans ?_ (sub_eq_zero.2 ((key k hw).trans (key (k.smul .I) (w := Complex.I • w) (hw.smul (f := fun _ => Complex.I) continuous_const)).symm))
  rw [← map_sub]
  congr 1 with Λ
  simp only [Complex.real_smul, average_cons (fun x => (g (adelicCoordinates n x) : ℂ)), Pi.sub_apply, moved, mul_right_comm _ (average ..).re, integral_mul_const]
  rw [i Λ k, i Λ (k.smul _), average_smul]
  simp only [Test.smul_apply, smul_eq_mul, mul_left_comm _ Complex.I, integral_const_mul]
  simp

end Measures
end FormsAsCovers.Boundary
