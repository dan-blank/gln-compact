import GaussianModel.SteinbergRankThree.Surface.Polarisation.Multiplicities
import GaussianModel.SteinbergRankThree.Surface.Polarisation.SmallSystems
import GaussianModel.SteinbergRankThree.Surface.Polarisation.MatrixApproximation
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Stars Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {ι : Type} [Finite ι] {T : ι → Frame Ω G P} {ψ : ι → Profile G}

theorem hasSubexponentialMultiplicity_pad (m : ∀ i, T i ∈ v.frames) (s : ∀ i, S.nhd ∈ 𝓝ˢ (tsupport (ψ i))) (w : ∀ i, S.bound * (ψ i).peak < (T i).width)
    (z : ∀ i, ψ i ≠ 0) : HasSubexponentialMultiplicity₂ v.const fun i => v.pad (T i) (ψ i) := by
  intro q p
  have b := S.bound_pos
  obtain ⟨r, r1, rfl⟩ : ∃ r, 0 < r - 1 ∧ r ^ 3 = q :=
    ⟨_, sub_pos.2 (Real.one_lt_rpow p (by positivity)), Real.rpow_inv_natCast_pow (by linarith) three_ne_zero⟩
  have out i : ∃ χ, (ψ i).Inside χ ∧ S.Fits (T i) χ ∧ χ.area ≤ r * (ψ i).area := by
    obtain ⟨χ, a, c, d, e⟩ := (ψ i).exists_outside (s i) (lt_min (sub_pos.2 ((lt_div_iff₀' b).2 (w i))) (mul_pos r1 (Divisor.area_pos.2 (z i))))
    grw [min_le_left] at d; grw [min_le_right] at e
    exact ⟨χ, a, ⟨v.subset (m i), c, (le_div_iff₀' b).1 (by linarith)⟩, by linarith⟩
  choose χ ins f ar using out
  have f' i := (f i).mono (ins i).le
  obtain ⟨β, g, β0, sm⟩ := ((eventually_all.2 fun i => (ins i).inGraphs).and (thin_ne_zero.and (thin_support S.nhd_mem))).exists
  obtain ⟨W, w0, w1, w2⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (S.bound * β.peak)).and
    (eventually_all.2 fun i => eventually_ge_atTop (T i).width))).exists
  refine ⟨(3 * W * (1 + (r - 1)⁻¹)) ^ 2 / β.area, List.ofFnRec fun n u Λ l => ?_⟩
  obtain ⟨R, t, wr⟩ := v.exists_frame (w := n * W + W) (by positivity)
  have fr : S.Fits R β := ⟨v.subset t, sm, by rw [wr]; exact le_add_of_nonneg_of_le (by positivity) w1⟩
  have s₁ : ∑ j, (T (u j)).width ≤ n * W := by simpa using sum_le_card_nsmul univ _ _ fun j _ => w2 (u j)
  have s₂ : ∑ j, S.bound * (χ (u j)).peak ≤ n * W := (sum_le_sum fun j _ => (f _).wide).trans s₁
  have s₃ : jets (T ∘ u) (χ ∘ u) ≤ r ^ n * jets (T ∘ u) (ψ ∘ u) := by
    rw [jets, jets, ← Fin.prod_const, ← prod_mul_distrib]
    gcongr ∏ j, ?_ with j
    · exact fun j _ => mul_nonneg (T _).unit_pos.le (χ _).area_nonneg
    · exact (mul_le_mul_of_nonneg_left (ar _) (T _).unit_pos.le).trans_eq (mul_left_comm ..)
  have s₄ : n + 1 ≤ (1 + (r - 1)⁻¹) * r ^ n := by
    grw [← one_add_mul_sub_le_pow (by linarith) n]
    field_simp; nlinarith [show 0 ≤ n * (r - 1) ^ 2 by positivity]
  have := R.unit_pos; have := Divisor.area_pos.2 β0; have := jets_pos (fun j => T (u j)) fun j => z (u j)
  rw [List.map_ofFn, List.prod_ofFn, List.length_ofFn]
  refine (Sys.hull_le_mul v.rich (v.source_prod_pad (fun j => m (u j)) _) (v.over_pad t fr β0) l).trans ?_
  rw [mul_comm, Sys.hull_eq_div, Sys.rank_mul, v.rank_pad fr, v.rank_prod_pad fun j => f' (u j), div_le_iff₀ (mul_pos (by positivity) this)]
  refine (v.star_le_width_mul_jets (fun j => m (u j)) (fun j => f (u j)) t (by rw [mul_sum]; linarith) (fun j => g (u j)) l).trans ?_
  calc _ ≤ R.unit * (3 * W * ((1 + (r - 1)⁻¹) * r ^ n)) ^ 2 * (r ^ n * jets (T ∘ u) (ψ ∘ u)) := by
        refine mul_le_mul ?_ s₃ (jets_nonneg ..) (by positivity)
        gcongr _ * ?_ ^ 2
        · exact add_nonneg R.width_pos.le (sum_nonneg fun j _ => add_nonneg (T _).width_pos.le (mul_nonneg b.le (χ _).peak_nonneg))
        · grw [sum_add_distrib, ← s₄]; linarith
    _ = _ := by simp only [Function.comp_def]; field_simp; ring

end SteinbergRankThree.Surface.Var
