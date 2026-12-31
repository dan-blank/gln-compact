import GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.HermiteReduction
import GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.CuspFormBound
import GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.ResonantSeries

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open mixedEmbedding (mixedSpace)
open Grand.Cusp (height detNorm detRoot shortest)
open Capelli (Weights IsOrbit)
open Newton (heightOn Fixes dom size)
open Polar (complex congruence)
open scoped Classical MatrixGroups

variable {n N : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedSpace E)}
  (e : ∀ w g i k, (ι g i k).2 w = g i k) (j : GaussianInt →+* 𝓞 E) (c : ∀ w z, (mixedEmbedding E (j z)).2 w = z) {x : GA n E}

theorem isEmpty_real : IsEmpty {w : InfinitePlace E // w.IsReal} :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩

theorem Reduces.polar [NeZero n] {Γ a} {ht : Capelli.Mat n → ℝ} (h : Reduces Γ ht a) : Polar.Reduces Γ (fun g => ht fun i j => g i j) a := by
  obtain ⟨C, h⟩ := h 4
  refine ⟨2 ^ a * C, fun g => ?_⟩
  have d : detAt ((fun i j => g i j, 1, 0) : Point n) = 1 := g.2
  obtain ⟨γ, m, R, r, p, q, l⟩ := h (fun i j => g i j, 1, 0) ⟨one_ne_zero, by simp [d]⟩ (by simp only [size, d]; norm_num [yAt])
  refine ⟨γ, m, 2 * R, by linarith, fun i k => (((norm_le_pi_norm _ k).trans (norm_le_pi_norm _ i)).trans p).trans (by linarith),
    fun i k => (q i k).trans (by linarith), ?_⟩
  rw [mul_pow, mul_left_comm]; exact mul_le_mul_of_nonneg_left l (by positivity)

include e c

theorem reduces_height [NeZero n] (z : N ≠ 0) (fin : compArch x = 1) (a) : Reduces (congruence n N) (fun g => (heightOn ι x g)⁻¹ ^ (n * a)) a := by
  have := isEmpty_real (E := E)
  have pos (g) := one_pos.trans_le (Newton.one_le_heightOn ι x g)
  refine reduces_congruence z (fun g => by have := pos g; positivity) fun ξ ne M => ?_
  obtain ⟨B, B1, BM, l⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop M).and (Grand.Cusp.height_compact (isCompact_singleton (x := x))))).exists
  filter_upwards [eventually_ge_atTop ((B * B) ^ (n * a))] with C big y hy s
  grw [← big, mul_assoc n n, pow_mul (min _ _) n, ← mul_pow]
  refine pow_le_pow_left₀ (inv_pos.2 (pos _)).le ?_ _
  rcases min_choice 1 ‖(fun i => (ξ i : ℂ)) ᵥ* (of y.1)⁻¹‖ with m | m <;> rw [m]
  · exact (inv_le_one_of_one_le₀ (Newton.one_le_heightOn ..)).trans (by simpa using one_le_mul_of_one_le_of_one_le B1 B1)
  obtain ⟨h, q, r⟩ : ∃ h : GL (Fin n) ℂ, heightOn ι x y.1 = height (x * archGL (ι h)) ∧ h.1 = (of y.1)⁻¹ :=
    ⟨(GeneralLinearGroup.mkOfDetNeZero _ hy.2)⁻¹, by simp only [heightOn, show y.1 ∈ Newton.invertibles n from hy.2, ↓reduceDIte], by simp; rfl⟩
  have root : detRoot (archGL (ι h)) = ‖detAt y‖⁻¹ := by
    have d (w) : (ι h).1.det.2 w = h.1.det :=
      (RingHom.map_det (R := mixedSpace E) (S := ℂ) ((Pi.evalRingHom _ w).comp (RingHom.snd _ _)) (ι h).1).trans
        (congrArg det (Matrix.ext fun i k => e w h i k))
    change detNorm (archGL (ι h)) ^ (Module.finrank ℚ E : ℝ)⁻¹ = _
    rw [Newton.detNorm_archGL, mixedEmbedding.norm_apply, Finset.prod_congr rfl fun w _ => by
      rw [mixedEmbedding.normAtPlace_apply_of_isComplex (IsTotallyComplex.isComplex w), d], Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Real.pow_rpow_inv_natCast (norm_nonneg _) Module.finrank_pos.ne', r]
    simp [detAt]
  have short : shortest (archGL (ι h)) ≤ ‖(fun i => (ξ i : ℂ)) ᵥ* (of y.1)⁻¹‖ := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    refine Grand.Cusp.shortest_le (ξ := fun i => j (ξ i)) (fun z => ne (funext fun i => ?_)) fun k => ⟨?_, fun v => ?_⟩
    · simpa [show (j (ξ i) : E) = 0 from congrFun z i] using (c ⟨w, IsTotallyComplex.isComplex w⟩ (ξ i)).symm
    · refine norm_prod_le_iff.2 ⟨?_, ?_⟩ <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_
      · exact isEmptyElim w
      refine le_of_eq_of_le (congrArg norm ?_) (norm_le_pi_norm ((fun i => (ξ i : ℂ)) ᵥ* (of y.1)⁻¹) k)
      change (arch (∑ i, algebraMap E (Adele E) (j (ξ i)) * archGL (ι h) i k)).2 w = ∑ i, (ξ i : ℂ) * (of y.1)⁻¹ i k
      simp only [map_sum, map_mul, arch_algebraMap, archGL_apply, arch_withArch, Prod.snd_sum, Finset.sum_apply, Prod.snd_mul, Pi.mul_apply, c, e, r]
    · have t (i) : ev v (archGL (ι h) i k) = (1 : GL (Fin n) _) i k := congrArg (fun g : GL (Fin n) _ => g i k) (comp_archGL (v := v) (ι h))
      change ‖ev v (∑ i, algebraMap E (Adele E) (j (ξ i)) * archGL (ι h) i k)‖ ≤ 1
      simpa [t, one_apply] using algebraMap_mem_integral (j (ξ k)) v
  have d : ‖detAt y‖ ≤ B := le_trans (sub_nonneg.1 (by unfold size; ring_nf; positivity)) (s.trans BM)
  have p := Grand.Cusp.shortest_pos (archGL (ι h))
  have u := (le_max_right ..).trans (l (archGL (ι h)) x rfl)
  rw [commute_archGL fin, ← q, root, div_le_iff₀ (by positivity), inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hy.2)] at u
  have := pos y.1
  grw [inv_le_iff_one_le_mul₀ this, u, d, short]; linarith

end FormsAsCovers.Infinity.Thom
