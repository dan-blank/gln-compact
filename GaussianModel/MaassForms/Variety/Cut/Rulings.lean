import GaussianModel.MaassForms.Variety.Cut.PoissonLemma
import GaussianModel.MaassForms.Variety.Cut.Existence

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Real
open scoped Nat
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X V W M Q : ∀ n, Sys (Ω n)} {a : ι → ℝ} {i : ι} {s : Finset ι} {δ Λ Λ' D E : ℝ}

theorem exists_axis [DecidableEq ι] (𝓕 : Varieties Ω ι) (i) (d : 0 ≤ D) : ∃ V, 𝓕.Box V (Pi.single i D) :=
  𝓕.exists_box fun l => by by_cases e : l = i <;> simp [e, d]

private theorem cls_le_axis [DecidableEq ι] (v : 𝓕.Even V (Pi.single i D)) (w : 𝓕.Even W (Pi.single i E)) (d : 0 < D) (e : 0 < E) :
    (D / E) • 𝓕.cls W ≤ 𝓕.cls V := by
  obtain ⟨T, -, o⟩ := exists_pad (a := 1) (fun p : ℕ × ℕ => (v.over.pow p.1).mul (w.over.pow p.2)) (by simp)
  have b (m : ℕ) : 𝓕.Box (V ^ m) (m • Pi.single i D) := by
    induction m with
    | zero => simpa using Box.one
    | succ m h => rw [pow_succ, succ_nsmul]; exact h.mul (v.box (i := i) (by simp +contextual))
  refine le_of_forall_le_add (𝓕.cls T.sys) fun ε p => ?_
  obtain ⟨m, lt⟩ := exists_nat_one_div_lt p
  obtain ⟨j, t⟩ := exists_timed (τ := (m + 1) * (D / E)) w.over (w.thin (by simp [e.ne'])) (by positivity)
  have h := ((T.isPad_mul (b (m + 1)) (by simpa using o (m + 1, 0))).hasCut_exact t w (fun r => by simpa [mul_assoc] using o (m + 1, r))
    (by simpa [mul_assoc, e.ne'] using T.width_pos i)).cls_le t (T.rational.mul (v.rational.pow _)) w.rational
  rw [cls_mul T.rational (v.rational.pow _), cls_pow v.rational, mul_smul, ← le_inv_smul_iff_of_pos (by positivity), smul_add, Nat.cast_succ,
    inv_smul_smul₀ (by positivity), add_comm] at h
  exact h.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right (by simpa using lt.le) (Nef.cls _).nonneg))

theorem Even.cls_axis [DecidableEq ι] (v : 𝓕.Even V (Pi.single i D)) : 𝓕.cls V = D • 𝓕.ruling i := by
  obtain rfl | d := (show 0 ≤ D by simpa [v.deg_eq] using 𝓕.deg_nonneg V i).eq_or_lt
  · simpa using cls_eq_zero (by simp [v.deg_eq])
  obtain ⟨W, w, e⟩ : ∃ W, 𝓕.Box W (Pi.single i 1) ∧ 𝓕.cls W = 𝓕.ruling i := by
    obtain rfl : ‹DecidableEq ι› = fun _ _ => Classical.propDecidable _ := Subsingleton.elim ..
    exact ⟨_, Classical.epsilon_spec (𝓕.exists_box fun l => by by_cases e : l = i <;> simp [e]), rfl⟩
  rw [← e]
  exact le_antisymm ((inv_smul_le_iff_of_pos d).1 (by simpa using cls_le_axis w.even v one_pos d)) (by simpa using cls_le_axis v w.even d one_pos)

theorem Box.cls_eq (v : 𝓕.Box V a) : 𝓕.cls V = ∑ i, a i • 𝓕.ruling i := by
  classical
  obtain ⟨W, w, e⟩ := v.exists_factors
  have (s : Finset ι) : 𝓕.Rational (∏ i ∈ s, W i) ∧ 𝓕.cls (∏ i ∈ s, W i) = ∑ i ∈ s, a i • 𝓕.ruling i := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ h => rw [prod_cons, sum_cons, cls_mul (w i).rational h.1, h.2, (w i).cls_axis]; exact ⟨(w i).rational.mul h.1, rfl⟩
  exact (cls_congr (by simpa [eq_comm] using e)).trans (this _).2

theorem up_ruling (𝓕 : Varieties Ω ι) (i) : ∀ᶠ k in 𝓕.slow, 𝓕.up k (𝓕.ruling i) = (𝓕.scale k).ruling i := by
  classical
  obtain ⟨V, v⟩ := 𝓕.exists_axis i zero_le_one
  filter_upwards [up_cls v.even.rational, v.slow] with k h w using by simpa [v.even.cls_axis, w.even.cls_axis] using h

variable [DecidableEq ι]

theorem newton (m : i ∈ s) (x : 𝓕.Over X) (v : 𝓕.Box V (Pi.single i δ)) (l : 0 ≤ Λ) (l' : 0 ≤ Λ') :
    𝓕.hullOver s X Λ + δ * 𝓕.hullOver (s.erase i) X Λ' ≤ 𝓕.hullOver s (X * V) (Λ + δ * Λ') := by
  have d : 0 ≤ δ := by simpa [v.even.deg_eq] using 𝓕.deg_nonneg V i
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨η, η0, small⟩ := hullOver_mul_le (Λ := Λ + δ * Λ') s (x.mul v.even.over) (by positivity) e
  refine le_of_eq_of_le (by simp) (le_of_tendsto (((tendsto_id (α := ℝ)).const_div_atTop δ).neg.rexp.mul_const
    (𝓕.hullOver s X Λ + δ * 𝓕.hullOver (s.erase i) X Λ')) ((eventually_gt_atTop 0).mono fun D p => ?_))
  obtain ⟨W, w⟩ := 𝓕.exists_axis i p.le
  obtain ⟨T, width, o⟩ := exists_pad (a := fun _ => η) (fun r : ℕ => v.even.over.mul (w.even.over.pow r)) fun _ => η0
  obtain ⟨j, t⟩ := exists_timed w.even.over (w.even.thin (by simp [p.ne'])) (div_nonneg d p.le)
  obtain ⟨C, c⟩ := ((T.isPad_mul v (by simpa using o 0)).hasCut_exact t w.even (by simpa only [mul_assoc]) (by simpa [p.ne'] using T.width_pos i)).exact t
  have h := ((c.mul_right x).hullOver_le (p := fun r => if r = 0 then Λ else D * Λ') (Λ := Λ + δ * Λ') t s 2 (fun _ _ => by positivity)
    ((mul_le_of_le_one_left (by positivity) (by simpa using t.nonneg)).trans (by simp [sum_range_succ, ← mul_assoc, p.ne']))).trans
      (le_of_eq_of_le (by congr 1; ac_rfl) (small _ T.rational (by simp [T.even.deg_eq, width])))
  refine (mul_le_mul_of_nonneg_left ?_ (exp_nonneg _)).trans h
  have y := c.over_left (exp_pos _)
  have a := hullOver_le_mul (s := s) x y l
  have b := mul_le_mul_of_nonneg_left ((mul_hullOver_erase_le m x w l').trans (hullOver_le_mul (x.mul w.even.over) y (by positivity))) t.nonneg
  simpa [sum_range_succ, ← mul_assoc, p.ne', mul_comm _ C] using add_le_add a b

end
end Maass.Varieties
