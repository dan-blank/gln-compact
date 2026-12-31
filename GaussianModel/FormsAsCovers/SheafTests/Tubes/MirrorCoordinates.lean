import GaussianModel.FormsAsCovers.SheafTests.Tubes.LineBeforeLattice
import GaussianModel.FormsAsCovers.SheafTests.Tubes.ChangeOfBasis

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory
open Matrix hiding vec diag
open NumberField
variable {n : ℕ} {c : Chain n} {g h : GL (Fin n) 𝔸}

theorem Stays.dualGL_inv_smul_mirror (s : Stays (g⁻¹ • c).mirror) : Stays ((dualGL g)⁻¹ • c.mirror) ∧
    absDet g * duration ((dualGL g)⁻¹ • c.mirror) = duration (g⁻¹ • c).mirror ∧ ∀ v, absDet g * age ((dualGL g)⁻¹ • c.mirror) v = age (g⁻¹ • c).mirror v := by
  have q := absDet_pos g
  have z : ((dualGL g)⁻¹ • c.mirror).z = 0 := by
    have := ((g⁻¹ • c).mirror.beginsSharp s.sharp).anomaly_nonneg two_ne_zero
    rw [mirror_anomaly _ (by simp), mul_nonneg_iff_of_pos_left q] at this
    rw [smul_z, z, max_eq_right (by simpa), zero_div]
  have stab (r) := mirror_stab (c := c) (g := g⁻¹) (r := r)
  have upto (a b φ) : (g⁻¹ • c).mirror.upto b φ - (g⁻¹ • c).mirror.upto a φ =
      absDet g * (((dualGL g)⁻¹ • c.mirror).upto b φ - ((dualGL g)⁻¹ • c.mirror).upto a φ) := by simp [mirror_upto, upto_smul]
  rw [map_inv] at stab
  generalize (g⁻¹ • c).mirror = X at *
  generalize (dualGL g)⁻¹ • c.mirror = Y at *
  have atomic {r} : X.Atomic r ↔ Y.Atomic r := by rw [Atomic, Atomic, stab]
  have pts {r} (R : Y.Atomic r) : points X (X.time 1 r) = points Y (Y.time 1 r) := by simp only [points, R.group_time 1, (atomic.2 R).group_time 1, stab]
  have sub {a b} (B : Y.Atomic b) (l : a ≤ b) : X.time 1 b - X.time 1 a = absDet g * (Y.time 1 b - Y.time 1 a) := by
    obtain ⟨φ, -, -, t⟩ := exists_narrow z B
    have A := B.mono l
    have i := points_mono Y (((Y.beginsSharp z).timed 1).mono.monotoneOn A B l)
    rw [← t z B le_rfl, ← t z A i, ← t s.sharp (atomic.2 B) (pts B).le, ← t s.sharp (atomic.2 A) ((pts A).trans_le i), upto]
  obtain ⟨a, A⟩ := Y.exists_atomic
  let f : ℝ ≃o ℝ := (OrderIso.mulLeft₀ _ q).trans (.addRight (X.time 1 a - absDet g * Y.time 1 a))
  have hf (t) : f t = absDet g * t + (X.time 1 a - absDet g * Y.time 1 a) := rfl
  have time {r} (R : Y.Atomic r) : X.time 1 r = f (Y.time 1 r) := by
    rw [hf]; obtain l | l := le_total a r
    exacts [by linarith [sub R l], by linarith [sub A l]]
  have e : stay X (grid n) = f '' stay Y (grid n) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨r, R, rfl⟩, p⟩
      replace R := atomic.1 R
      exact ⟨_, ⟨R.time_mem 1, pts R ▸ p⟩, (time R).symm⟩
    · rintro _ ⟨_, ⟨⟨r, R, rfl⟩, p⟩, rfl⟩
      exact time R ▸ ⟨(atomic.2 R).time_mem 1, (pts R).trans p⟩
  have s' : Stays Y := ⟨z, (e ▸ s.nonempty).of_image⟩
  rw [s.stay_eq, s'.stay_eq, f.image_Ico, Ico_eq_Ico_iff (.inl s.start_lt)] at e
  refine ⟨s', by simp only [duration, e, hf]; ring, fun v => ?_⟩
  obtain rfl | o := eq_or_ne v 0
  · simp
  obtain ⟨t, k⟩ := f.surjective (start X - age X v)
  have p {b} (l : b ≤ start Y) : t ≤ b ↔ start Y - age Y v ≤ b := by
    obtain ⟨r, R, rfl⟩ := Y.exists_time (s'.mem_times (l.trans_lt s'.start_lt))
    rw [← f.le_iff_le, k, ← s.mem_points o, ← s'.mem_points o, ← time R, pts R]
  rw [((p (sub_le_self _ (s'.age_nonneg v))).2 le_rfl).antisymm ((p (f.le_iff_le.1 (by linarith [e.1, s.age_nonneg v]))).1 le_rfl), e.1, hf, hf] at k
  linarith

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

end FormsAsCovers.Tube
