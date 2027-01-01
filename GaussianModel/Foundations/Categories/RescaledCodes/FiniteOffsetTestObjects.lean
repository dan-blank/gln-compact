import GaussianModel.Foundations.CodesAndCurves.CodesAnyClasses

noncomputable section
namespace GaussianFoundations.Cat
open Filter Topology Probe
variable {Z : Flow} {L L' : Lin} [World L] [World L'] {S : Set Site} {A : Z → L.Sub Unit}

structure FiniteOffsetProbes (S : Set Site) (A : Z → L.Sub Unit) where
  depth : ℝ → ℝ
  depth_pos {ε} : 0 < ε → 0 < depth ε
  offsets : ℕ → Finset Z
  bounded (m) : ∀ σ ∈ offsets m, Z.pos σ ∈ Set.Icc (-1) 1
  part : (ℤ × ℕ) × Z → L.Div
  nonneg (q) : 0 ≤ part q
  inf : Pairwise fun q q' => part q ⊓ part q' = 0
  total (i) : ∑ σ ∈ offsets i.2, ddeg (part (i, σ)) = 1
  Y : ℤ × ℕ → Z → L.Sub Unit
  neutral (i z) : Neutral (Y i z)
  on (i z) : On S (Y i z)
  rk_eq (i z z') : rk (Y i z) = rk (A z')
  far : ∃ c > 0, ∀ i z z', c ≤ dist (A z) (Y i z')
  congruent {ε q} : 0 < ε → 0 < ddeg (part q) → ∀ z, distAt ((depth ε * Z.exp z) • part q) (A z) (Y q.1 (z * q.2)) ≤ ε + 1 / (q.1.2 + 1)

namespace FiniteOffsetProbes
variable (M : FiniteOffsetProbes S A)

include M

def bounds (b : Shape Z) (C : ℝ) : Bounds Z := ⟨b, C, _, Z.isCompact_setOf_pos_mem_Icc (-1) 1, M.depth, M.depth_pos⟩

theorem rich {b : Shape Z} {C} (f : b.Fits C A) (f' : ∀ i, b.Fits 0 (M.Y i)) {𝒰} {ξ : ℕ → ℝ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun n => (ξ n).exp) L')
    {A' : Z → L'.Sub Unit} (t : ∀ z, Λ.To (fun n => A (z * Z.real (ξ n))) (A' z)) : Rich (M.bounds b C) Λ.constants.toClass A' := by
  let J i : Window L (M.bounds b C).offsets := .finite (M.offsets i.2) (σ := id) (fun σ => M.nonneg (i, σ)) (fun _ _ n => M.inf (by simpa))
    (M.bounded _) (M.total i)
  choose p hY hJ using fun x : ℝ => Probe.exists_limit Λ (b := M.bounds b C) (A := fun n z => A (z * Z.real (ξ n))) t
    (Y := fun n z => M.Y (⌊x * n⌋, n) (z * Z.real (ξ n))) (fun n => by simpa using! (f' _).translate₀ _) tendsto_const_nhds
    (fun n => J (⌊x * n⌋, n)) fun ε e z η l => by
      filter_upwards [Λ.le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (sub_pos.2 l))] with n (l : _ ≤ _)
      have d := (mul_pos (M.depth_pos e) (Z.exp_pos (z * Z.real (ξ n)))).le
      rw [mul_assoc, ← Z.exp_real, ← Z.exp_mul]
      refine Window.finite_crosses _ _ _ _ _ d ((Finset.sum_le_sum fun σ _ => ?_).trans
        ((Finset.sum_mul ..).symm.trans ((congrArg (· * _) (M.total (⌊x * n⌋, n))).trans (one_mul _))).le)
      rw [lenDist, map_smul, smul_eq_mul, mul_comm _ (ddeg _), mul_assoc (ddeg _)]
      obtain h | h := (divisor_degree_nonneg (M.nonneg ((⌊x * n⌋, n), σ))).eq_or_lt
      · simp [← h]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ d) h.le
      simpa only [id, mul_assoc, Z.real_comm] using (M.congruent e h (z * Z.real (ξ n))).trans (le_sub_iff_add_le'.1 l)
  refine ⟨b.fits_limit Λ (A := fun n z => A (z * Z.real (ξ n))) (fun n => by simpa using! f.translate (Z.real (ξ n))) t, p,
    fun x z => ⟨_, hY x z, fun _ => M.neutral ..⟩, Window.separate_limit Λ hJ fun x y e => ?_⟩
  filter_upwards [Λ.le_atTop ((tendsto_natCast_atTop_atTop.const_mul_atTop (abs_sub_pos.2 e)).eventually_ge_atTop 1)] with n (l : _ ≤ _)
  have e i : (J i).part .univ = _ := Window.finite_univ ..
  rw [e, e, sum_inf_sum (fun _ => M.nonneg _) (fun _ => M.nonneg _) fun _ _ _ _ => M.inf fun e => l.not_gt ?_, map_zero]
  simpa [← sub_mul] using Int.abs_sub_lt_one_of_floor_eq_floor (congrArg (·.1.1) e)

end FiniteOffsetProbes
end GaussianFoundations.Cat
