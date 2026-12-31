import GaussianModel.FormsAsCovers.Boundary.HodgeClass.CompositionRank

noncomputable section
namespace FormsAsCovers.Boundary.Hodge
open CategoryTheory Limits Real RamanujanBound FormsAsCovers.Bound.Layers MeasureTheory
variable {D D' : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  [IsTriangulated D'] {σ : Stability D} {τ : Stability D'} {A B C X : D} {a b θ : ℝ} {f : A ⟶ B} {g : B ⟶ C}

theorem rank_le_mono (t : IsTri f g) (u : X ⟶ A) : rankAt σ a u ≤ rankAt σ a (u ≫ f) + σ.rk (a - π / 2) C := by
  obtain ⟨e, t⟩ := t.inv
  have := (rankAt_ghost σ a t u (𝟙 _)).trans (add_le_add_right ((rankAt_left ..).trans (by simpa using rankAt_comp_le σ a (𝟙 _) e)) _)
  rw [Category.comp_id, σ.rk_shift] at this
  convert this using 3; push_cast; ring

theorem rank_le_epi (t : IsTri f g) (v : C ⟶ X) : rankAt σ a v ≤ rankAt σ a (g ≫ v) + σ.rk (a + 3 * π / 2) A := by
  obtain ⟨e, t⟩ := t.rot
  have x := rankAt_ghost σ a t (𝟙 _) v
  have y := rankAt_comp_le σ a e (𝟙 _)
  rw [σ.rk_shift, show a + π / 2 + (1 : ℤ) * π = a + 3 * π / 2 by push_cast; ring] at y
  simp only [Category.id_comp, Category.comp_id] at x y; linarith

theorem mass_le_rk (h : σ.Between (θ - π / 3) (θ + π / 3) X) : σ.mass X / 2 ≤ σ.rk θ X := by
  refine le_of_eq_of_le (by simp [div_eq_mul_inv]) (integral_mono_ae (integrable_const (2⁻¹ : ℝ)) (σ.integrable (by fun_prop) _) ((σ.ae_of_between h).mono fun t m => ?_))
  have l : |t - θ| ≤ π / 3 := abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩
  simpa [Stability.arch_of_le (l.trans (by linarith [pi_pos]))] using cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) l

theorem rk_le_edge (h : σ.Between (a - 1 / 40) (a + 1 / 40) X) (e : |a - θ| = π / 2) : σ.rk θ X ≤ σ.mass X / 40 := by
  refine (integral_mono_ae (σ.integrable (by fun_prop) _) (integrable_const (40⁻¹ : ℝ)) ((σ.ae_of_between h).mono fun t m => ?_)).trans_eq (by simp [div_eq_mul_inv])
  have l : |a - t| ≤ 1 / 40 := abs_le.2 ⟨by linarith [m.2], by linarith [m.1]⟩
  exact (sin_pi_div_two_sub _).ge.trans ((sin_le (sub_nonneg.2 (min_le_right ..))).trans
    (sub_le_comm.1 (le_min (by linarith [abs_sub_le a t θ]) (by simp))))

variable {U : D ⥤ D'} [U.CommShift ℤ] [U.IsTriangulated] (turn : σ.Turns τ.toSlicing U.obj (1 / 80))
include turn

variable {T : D ⥤ D} [T.CommShift ℤ] [T.IsTriangulated] (low : σ.Lowers σ.toSlicing T.obj (π / 8)) {y : ∀ X, X ⟶ T.obj X}
  (comm : ∀ {A B} (f : A ⟶ B), f ≫ y B = y A ≫ T.map f)
include low comm

theorem rank_slice (X) : rankAt τ (θ - 3 * π / 8) (U.map (y (σ.slice θ (θ + π / 4) X))) ≤ rankAt τ (θ - 3 * π / 8) (U.map (y X)) := by
  have := two_le_pi
  obtain ⟨⟨_, p, t⟩, lo, -⟩ := σ.cuts_lo (show θ ≤ θ + π / 4 by linarith) X
  grw [rank_le_epi (t.map U), τ.rk_of_below (turn.below lo), ← U.map_comp, comm, U.map_comp, rankAt_left,
    rank_le_mono (((σ.isTri (θ + π / 4) X).map T).map U), τ.rk_of_above (turn.above (low (σ.above_hi ..))), ← U.map_comp, ← comm, U.map_comp, rankAt_right]
  simp

end FormsAsCovers.Boundary.Hodge
