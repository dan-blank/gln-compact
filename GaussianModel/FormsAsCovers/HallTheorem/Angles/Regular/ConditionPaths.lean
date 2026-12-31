import GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.PolynomialRootPath
import GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.BoundTransfer

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology

variable {r : ℕ} {s : Setting r} {σ ρ : Stability s.D} {β δ S : ℝ}

def IsPath (τ : unitInterval → Stability s.D) : Prop := ∀ t, ∀ ε > 0, ∀ᶠ u in 𝓝 t, (τ t).Turns (τ u).toSlicing id ε

def Close (σ ρ : Stability s.D) (β : ℝ) : Prop := (∀ X, σ.below (π / 2 - β) X → ρ.below (π / 2) X) ∧ ∀ X, σ.above (π / 2 + β) X → ρ.above (π / 2) X

theorem Close.improve (h : Close σ ρ 1) (m : β ∈ Ioc 0 (1 / 2)) (small : δ < sin β) (near : ∀ X, |σ.proj 0 X - ρ.proj 0 X| ≤ δ * σ.mass X) : Close σ ρ β := by
  have := two_le_pi; have ⟨_, _⟩ := m
  have lo (X) := below_imp_iff.2 h.2 _ (ρ.below_lo (π / 2) X); have hi (X) := below_imp_iff.1 h.1 _ (ρ.above_hi (π / 2) X)
  refine ⟨fun X l => isZero_hi.1 (σ.isZero_of_mass ?_), fun X u => isZero_lo.1 (σ.isZero_of_mass ?_)⟩
  · have w : σ.Between _ _ _ := ⟨hi X, (ρ.isExt (π / 2) X).below₃ (lo X) l⟩
    have a := σ.mass_mul_cos_le (θ := 0) (w := π / 2 - β) w.mono (by angles)
    have b := ρ.proj_nonneg (θ := 0 + π) ⟨(ρ.above_hi (π / 2) X).mono, (h.1 _ (w.2.shift 1)).of_shift⟩
    rw [cos_pi_div_two_sub] at a; rw [ρ.proj_add_pi] at b
    nlinarith only [a, b, small, le_of_abs_le (near (ρ.hi (π / 2) X))]
  · have w : σ.Between _ _ _ := ⟨(ρ.isExt (π / 2) X).above₁ u (hi X), lo X⟩
    have a := σ.mass_mul_cos_le (θ := 0 + π) (w := π / 2 - β) w.mono (by angles)
    have b := ρ.proj_nonneg (θ := 0) ⟨(h.2 _ (w.1.shift (-1))).of_shift, (ρ.below_lo (π / 2) X).mono⟩
    rw [cos_pi_div_two_sub, σ.proj_add_pi] at a
    nlinarith only [a, b, small, neg_le_of_abs_le (near (ρ.lo (π / 2) X))]

theorem IsPath.close {τ : unitInterval → Stability s.D} (path : IsPath τ) (speed : Speed (τ 0) S) (S0 : 0 ≤ S) (m : β ∈ Ioc 0 (1 / 2)) (small : δ < sin β)
    (near : ∀ t X, |(τ 0).proj 0 X - (τ t).proj 0 X| ≤ δ * (τ 0).mass X)
    (drop : ∀ t, ∀ ε > (0 : ℝ), ∃ a : ℚ, |(a : ℝ)| ≤ ε ∧ ∃ b > 0, ∀ X, ((τ t).below (π / 2 + b) X → (τ t).below (π / 2 - b) ((s.T a).obj X)) ∧
      ((τ t).above (π / 2 - b) X → (τ t).above (π / 2 + b) ((s.T (-a)).obj X))) (t) : Close (τ 0) (τ t) β := by
  have ⟨_, _⟩ := m
  refine (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun t => Close (τ 0) (τ t) β) ((IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_) 0 t).mp
    ⟨fun _ l => l.mono, fun _ u => u.mono⟩
  obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt one_half_pos S
  obtain ⟨a, le, b, b0, drop⟩ := drop t ε pos
  grw [← le] at lt
  have key {u v} (x : (τ t).Turns (τ u).toSlicing id b) (y : (τ t).Turns (τ v).toSlicing id b) (h : Close (τ 0) (τ u) β) : Close (τ 0) (τ v) β :=
    Close.improve ⟨fun X l => ((y.below ((drop _).1 (x.symm.below (h.1 _ (((speed (-a)).below l).mono (by simp; angles)))))).of_iso (s.cancel X)).mono,
      fun X l => ((y.above ((drop _).2 (x.symm.above (h.2 _ ((speed a).above l).mono)))).of_iso (s.cancel X)).mono⟩ m small (near v)
  exact (path t b b0).mono fun u h => propext ⟨key h ((Turns.refl _).mono b0.le), key ((Turns.refl _).mono b0.le) h⟩

end FormsAsCovers.Hall.Angles.Regular
