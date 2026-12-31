import GaussianModel.FormsAsCovers.RankModules.Heart.StandardCondition

noncomputable section
namespace FormsAsCovers.GenericFibreTheory.Roofs
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes FormsAsCovers.Shear FormsAsCovers.Labels

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] {E : D} {a b θ w : ℝ} {r : ℕ}

theorem nonpos_of_thin {ζ : D → ℝ} (add : TriAdditive ζ) (l : a ≤ b) (e : σ.Between a b E)
    (h : ∀ w ∈ Ioc (0 : ℝ) 1, ∀ θ ∈ Icc a b, ∀ E, σ.Between (θ - w) θ E → ζ E ≤ 2 * w * σ.mass E) : ζ E ≤ 0 := by
  refine ge_of_tendsto (x := nhdsWithin (0 : ℝ) (Ioi 0)) (f := fun w => 2 * w * σ.mass E)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (Filter.mem_of_superset (Ioc_mem_nhdsGT one_pos) fun w m => ?_)
  exact e.induction (P := fun E => ζ E ≤ 2 * w * σ.mass E) m.1 l (fun s t E _ _ _ _ k => h w m t ⟨by linarith, ‹_›⟩ E k.mono)
    fun _ _ _ _ c p q => by rw [add c.1, σ.mass_cuts c]; linarith

theorem mass_le_proj (e : σ.Between (θ - 1) (θ + 1) E) : σ.mass E ≤ 2 * σ.proj θ E := by
  have := pi_gt_three
  have := σ.mass_mul_cos_le (θ := θ) (w := π / 3) e.mono (by angles)
  rw [cos_pi_div_three] at this; linarith

theorem rank_eq_frame (σ : Stability D) (θ : ℝ) (E : D) : Shear.rank σ E = cos θ * σ.proj θ E + sin θ * σ.proj (θ - π / 2) E := by
  simp only [Shear.rank, Stability.proj, cos_sub_pi_div_two, sin_sub_pi_div_two]
  linear_combination -(σ.Z E).re * cos_sq_add_sin_sq θ

theorem proj_thin (e : σ.Between (θ - w) θ E) (m : w ∈ Ioc 0 1) : σ.proj (θ - π / 2) E ∈ Icc 0 (w * σ.mass E) := by
  have := pi_gt_three; have := m.1; have := m.2
  refine ⟨σ.proj_nonneg e.mono, ?_⟩
  by_cases z : IsZero E
  · rw [(σ.proj_additive _).zero z, σ.mass_zero z, mul_zero]
  obtain ⟨-, t, ⟨p, q⟩, k⟩ := σ.proj_sector e z
  rw [k, show t - (θ - π / 2) = π / 2 - (θ - t) by ring, cos_pi_div_two_sub, mul_comm]
  exact mul_le_mul ((sin_le (by linarith)).trans (by linarith)) (σ.norm_Z_le E) (norm_nonneg _) m.1.le

theorem slopes_of_close (up : ∀ {θ E}, σ.below θ E → σ.below θ (F.obj E)) (low : σ.Lowers σ.toSlicing F.obj 1)
    (close : ∀ θ E, |σ.proj θ E - σ.proj θ (F.obj E)| ≤ 1 / 4 * σ.mass E) (e : σ.Between (-1) 1 E) :
    Slopes σ (fun E => Shear.rank σ (F.obj E)) (1 / 2) 2 E := by
  have := pi_gt_three
  have add := rank_additive σ
  have mid {E} (e : σ.Between (-1) 1 E) : Shear.rank σ E / 2 ≤ Shear.rank σ (F.obj E) ∧ Shear.rank σ (F.obj E) ≤ 2 * Shear.rank σ E := by
    rw [rank_eq_proj]
    constructor <;> linarith [abs_le.1 (close 0 E), mass_le_proj (θ := 0) e.mono, σ.mass_nonneg E]
  have thin {w θ E} (m : w ∈ Ioc (0 : ℝ) 1) (l : θ ∈ Icc (-(π / 2)) (π / 2)) (e : σ.Between (θ - w) θ E) :
      |sin θ * σ.proj (θ - π / 2) E| ≤ w * σ.mass E ∧ 0 ≤ σ.proj (θ - π / 2) (F.obj E) ∧
        cos θ * σ.proj θ E ≤ cos θ * (2 * σ.proj θ (F.obj E)) ∧ cos θ * σ.proj θ (F.obj E) ≤ cos θ * (2 * σ.proj θ E) := by
    have := m.2
    refine ⟨?_, σ.proj_nonneg ⟨(low e.1).mono, (up e.2).mono⟩, ?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg (proj_thin e m).1]; exact (mul_le_of_le_one_left (proj_thin e m).1 (abs_sin_le_one θ)).trans (proj_thin e m).2
    all_goals
      refine mul_le_mul_of_nonneg_left ?_ (cos_nonneg_of_mem_Icc l)
      linarith [abs_le.1 (close θ E), mass_le_proj (θ := θ) e.mono, σ.mass_nonneg E]
  refine ⟨e.mono, fun {A B} t x y => ?_, fun {A B} t x y => ?_⟩
  · have c := σ.isExt 0 A
    have := nonpos_of_thin (ζ := fun E => Shear.rank σ E - 2 * Shear.rank σ (F.obj E)) (fun _ _ _ t => by linarith [add t, add (t.map F)])
      (by angles) (x.2.between_hi 0) fun w m θ l E e => by
      obtain ⟨p, q, k, -⟩ := thin m ⟨by linarith [l.1], l.2⟩ e
      simp only [rank_eq_frame σ θ]
      linarith [abs_le.1 p, mul_nonneg (sin_nonneg_of_nonneg_of_le_pi l.1 (by linarith [l.2])) q]
    linarith [add c, add (c.map F), (mid ((t.above₁ e.1 y.1).between_lo 0).mono).1]
  have c := σ.isExt 0 B
  have := nonpos_of_thin (ζ := fun E => Shear.rank σ (F.obj E) - 2 * Shear.rank σ E) (fun _ _ _ t => by linarith [add t, add (t.map F)])
    (by angles) (y.1.between_lo 0) fun w m θ l E e => by
    obtain ⟨p, q, -, k⟩ := thin m ⟨l.1, by linarith [l.2]⟩ e
    simp only [rank_eq_frame σ θ]
    linarith [abs_le.1 p, mul_nonpos_of_nonpos_of_nonneg (sin_nonpos_of_nonpos_of_neg_pi_le l.2 (by linarith [l.1])) q]
  linarith [add c, add (c.map F), (mid ((t.below₃ x.2 e.2).between_hi 0).mono).2]

end

end FormsAsCovers.GenericFibreTheory.Roofs
