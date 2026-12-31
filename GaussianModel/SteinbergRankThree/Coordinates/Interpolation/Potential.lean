import GaussianModel.SteinbergRankThree.Coordinates.Interpolation.HaarVolume

noncomputable section

namespace SteinbergRankThree.Coordinates
open intervalIntegral

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {z : Fin 3 → F} {B r ρ ρ' : ℝ}

@[irreducible] def discVol (z : Fin 3 → F) (r : ℝ) : ℝ := rowVol {x | ‖dot z x‖ ≤ r}

@[irreducible] def potential (z : Fin 3 → F) (ρ : ℝ) : ℝ := ∫ r in 0..ρ, discVol z r / r

theorem discVol_nonneg (z : Fin 3 → F) (r) : 0 ≤ discVol z r := by rw [discVol]; exact RowVol.nonneg _

theorem discVol_div_of_nonpos (z : Fin 3 → F) (n : r ≤ 0) : discVol z r / r = 0 := by
  obtain rfl | n := n.eq_or_lt
  · simp
  · simp [discVol, (n.trans_le (norm_nonneg _)).not_ge]

theorem discVol_div_nonneg (z : Fin 3 → F) (r) : 0 ≤ discVol z r / r :=
  (le_total r 0).elim (discVol_div_of_nonpos z · |>.ge) (div_nonneg (discVol_nonneg z r))

theorem potential_of_nonpos (z : Fin 3 → F) (n : ρ ≤ 0) : potential z ρ = 0 := by
  rw [potential, integral_congr (g := 0) fun r m => discVol_div_of_nonpos z (m.2.trans (max_le le_rfl n))]; simp

@[simp] theorem potential_zero (z : Fin 3 → F) : potential z 0 = 0 := potential_of_nonpos z le_rfl

theorem potential_nonneg (z : Fin 3 → F) (ρ) : 0 ≤ potential z ρ := by
  obtain n | p := le_total ρ 0
  · rw [potential_of_nonpos z n]
  · rw [potential]; exact integral_nonneg_of_forall p (discVol_div_nonneg z)

theorem discVol_smul (z : Fin 3 → F) {c : F} (n : c ≠ 0) (r) : discVol (c • z) r = discVol z (r / ‖c‖) := by
  simp [discVol, dot_smul_left, le_div_iff₀' (norm_pos_iff.2 n)]

theorem potential_div_eq (z : Fin 3 → F) {c : ℝ} (n : c ≠ 0) (ρ) : potential z (ρ / c) = ∫ r in 0..ρ, discVol z (r / c) / r := by
  have := inv_mul_integral_comp_div (f := fun r => discVol z r / r) (a := 0) (b := ρ) (c := c)
  rw [zero_div] at this
  rw [potential, ← this, ← integral_const_mul]
  congr! 2; field_simp

theorem potential_smul (z : Fin 3 → F) {c : F} (n : c ≠ 0) (ρ) : potential (c • z) ρ = potential z (ρ / ‖c‖) := by
  rw [potential_div_eq z (norm_ne_zero_iff.2 n)]; simp only [potential, discVol_smul z n]

namespace HasBoundedDistortion
variable [IsUltrametricDist F] (h : HasBoundedDistortion z B) {γ : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]}
include h

theorem disc_subset (r) : {x | ‖dot z x‖ ≤ r} ⊆ Metric.closedBall 0 (B * r) := fun x l =>
  mem_closedBall_zero_iff.2 ((h x).2.trans (mul_le_mul_of_nonneg_left l h.pos.le))

theorem discVol_mono : Monotone (discVol z) := fun a b l => by
  simp only [discVol]; exact RowVol.mono (fun _ k => le_trans k l) (h.disc_subset b)

theorem discVol_le (p : 0 ≤ r) : discVol z r ≤ (B * r) ^ 3 := by
  rw [discVol]; exact (RowVol.mono (h.disc_subset r) subset_rfl).trans (RowVol.ball_bounds (mul_nonneg h.pos.le p)).2

theorem le_discVol (p : 0 ≤ r) : (r / (ℓ * B)) ^ 3 ≤ discVol z r := by
  rw [discVol, mul_comm, ← div_div]
  exact (RowVol.ball_bounds (div_nonneg p h.pos.le)).1.trans
    (RowVol.mono (fun x l => (h x).1.trans ((le_div_iff₀' h.pos).1 (mem_closedBall_zero_iff.1 l))) (h.disc_subset r))

theorem discVol_site (d : γ.det ≠ 0) (r) : discVol (Coordinates.site z γ) r = discVol z r / ‖γ.det‖ := by
  simp only [discVol, dot_site]
  rw [eq_div_iff (norm_ne_zero_iff.2 d), mul_comm]; exact RowVol.vecMul d {x | ‖dot z x‖ ≤ r}

theorem discVol_div_le (r) : discVol z r / r ≤ B ^ 3 * r ^ 2 := by
  have := h.pos
  obtain n | p := le_or_gt r 0
  · rw [discVol_div_of_nonpos z n]; positivity
  · grw [div_le_iff₀ p, h.discVol_le p.le]; exact le_of_eq (by ring)

theorem integrable (a b) : IntervalIntegrable (fun r => discVol z r / r) MeasureTheory.volume a b :=
  .mono_fun' (g := fun r => B ^ 3 * r ^ 2) (Continuous.intervalIntegrable (by fun_prop) ..)
    (h.discVol_mono.measurable.div measurable_id).aestronglyMeasurable
    (.of_forall fun r => (abs_of_nonneg (discVol_div_nonneg z r)).trans_le (h.discVol_div_le r))

theorem potential_sub (a b) : potential z b - potential z a = ∫ r in a..b, discVol z r / r := by
  simp only [potential]; exact integral_interval_sub_left (h.integrable ..) (h.integrable ..)

theorem potential_mono : Monotone (potential z) := fun a b l => by
  rw [← sub_nonneg, h.potential_sub]; exact integral_nonneg_of_forall l (discVol_div_nonneg z)

theorem potential_le_of {c : ℝ} (l : ∀ r > 0, discVol z r ≤ c * r ^ 3) (p : 0 ≤ ρ) : potential z ρ ≤ c * ρ ^ 3 / 3 := by
  rw [potential]
  refine (integral_mono_on_of_le_Ioo (g := fun r => c * r ^ 2) p (h.integrable ..) (Continuous.intervalIntegrable (by fun_prop) ..)
    fun r m => (div_le_iff₀ m.1).2 (by linarith [l r m.1])).trans ?_
  norm_num [mul_div_assoc]

theorem le_potential_of {c : ℝ} (l : ∀ r > 0, c * r ^ 3 ≤ discVol z r) (p : 0 ≤ ρ) : c * ρ ^ 3 / 3 ≤ potential z ρ := by
  rw [potential]
  refine (integral_mono_on_of_le_Ioo (f := fun r => c * r ^ 2) p (Continuous.intervalIntegrable (by fun_prop) ..) (h.integrable ..)
    fun r m => (le_div_iff₀ m.1).2 (by linarith [l r m.1])).trans' ?_
  norm_num [mul_div_assoc]

theorem potential_le (p : 0 ≤ ρ) : potential z ρ ≤ (B * ρ) ^ 3 := by
  linarith [h.potential_le_of (fun r q => (h.discVol_le q.le).trans_eq (mul_pow ..)) p, potential_nonneg z ρ]

theorem le_potential (p : 0 ≤ ρ) : (ρ / (ℓ * B)) ^ 3 / 3 ≤ potential z ρ :=
  (h.le_potential_of (c := (ℓ * B)⁻¹ ^ 3) (fun r q => (h.le_discVol q.le).trans_eq' (by ring)) p).trans_eq' (by ring)

theorem potential_site (d : γ.det ≠ 0) (ρ) : potential (Coordinates.site z γ) ρ = potential z ρ / ‖γ.det‖ := by
  simp only [potential, h.discVol_site d, div_right_comm _ ‖γ.det‖, integral_div]

end HasBoundedDistortion

end SteinbergRankThree.Coordinates
