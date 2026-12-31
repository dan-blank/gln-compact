import GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.FixedSystem

noncomputable section

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Power

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓢} {𝓕 : Family V 𝓢} {X Y K M : ℕ → Sys Ω} {Λ σ u ε : ℝ}

theorem vol_nonneg (x : 𝓕.Rational X) : 0 ≤ 𝓕.vol X := vol_eq_low x ▸ low_nonneg ..

theorem vol_pow (x : 𝓕.Rational X) (j : ℕ) : 𝓕.vol (X ^ j) = j ^ 2 * 𝓕.vol X := by rw [vol_eq_low x, vol_eq_low (x.pow j), low_pow x]

theorem Dominates.vol_le (h : 𝓕.Dominates X Y) (x : 𝓕.Rational X) (y : 𝓕.Over Y) : 𝓕.vol Y ≤ 𝓕.vol X := by
  rw [vol_eq_low x, vol_eq_low (h.rational x y)]; exact low_le_of_dominates h x y

theorem Covers.vol_le (h : 𝓕.Covers X Y) (x : 𝓕.Rational X) (y : 𝓕.Over Y) : 𝓕.vol Y ≤ 𝓕.vol X := (h.dominates x.over y).vol_le x y

theorem Null.vol_mul (y : 𝓕.Null Y) (x : 𝓕.Rational X) : 𝓕.vol (X * Y) = 𝓕.vol X := by
  rw [vol_eq_low x, vol_eq_low (x.mul y.rational), low_mul_null x y]

theorem tendsto_vol (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : Tendsto (fun j : ℕ => 𝓕.vol (X ^ j * Y) / j ^ 2) atTop (𝓝 (𝓕.vol X)) := by
  simpa only [vol_eq_low x, vol_eq_low ((x.pow _).mul y)] using tendsto_low x y

theorem sqrt_vol_add_le (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : √(𝓕.vol X) + √(𝓕.vol Y) ≤ √(𝓕.vol (X * Y)) := by
  rw [vol_eq_low x, vol_eq_low y, vol_eq_low (x.mul y)]; exact sqrt_low_add_le x y

theorem vol_le_of_narrow {C : ℝ} (x : 𝓕.Rational X) (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, V.Narrow (X n ^ j) (C * j * 𝓕.unit n) (1 / 4)) :
    𝓕.vol X ≤ 32 * C ^ 2 := vol_eq_low x ▸ (above_low x.over).le h.frequently

theorem exists_vol_pos (𝓕 : Family V) : ∃ X, 𝓕.Rational X ∧ 0 < 𝓕.vol X :=
  have := 𝓕.neBot_pads 𝓕.unit_pos; let ⟨_, x, h⟩ := (pads_low 𝓕).exists; ⟨_, x, by linarith [vol_eq_low x]⟩

theorem PositivePartCovers.vol_le {α : Type} {s : Finset α} {c} {X : α → ℕ → Sys Ω} (h : 𝓕.PositivePartCovers s c X) (r : ∀ a ∈ s, 𝓕.Rational (X a)) (m : 𝓕.Rational M)
    {e e' : α → ℕ} {t : ℝ} (t0 : 0 ≤ t) (l : ∀ a ∈ s, e' a + t * c a ≤ e a) : 𝓕.vol (M * ∏ a ∈ s, X a ^ e' a) ≤ 𝓕.vol (M * ∏ a ∈ s, X a ^ e a) := by
  have (e : α → ℕ) := vol_eq_low (m.mul (.prod fun a i => (r a i).pow (e a)))
  rw [this, this]; exact low_le_of_outweighs h r m t0 l

theorem sum_hull_le {α : Type} {s : Finset α} {c Λ : α → ℝ} (x : 𝓕.Rational X) (c0 : ∀ a ∈ s, 0 ≤ c a) (l : ∀ a ∈ s, 0 ≤ Λ a)
    (h : ∀ u ≥ 0, ∑ a ∈ s, c a * min u (Λ a) ≤ √u) : ∑ a ∈ s, c a * 𝓕.hull X (Λ a) ≤ √(𝓕.vol X) := vol_eq_low x ▸ sum_hull_le_low x c0 l h

theorem le_vol (x : 𝓕.Rational X) (h : u ≤ 𝓕.hull X u) : u ≤ 𝓕.vol X := vol_eq_low x ▸ le_low_of_hull x h

theorem pure_of_le (x : 𝓕.Rational X) (h : 𝓕.vol X ≤ 𝓕.hull X (𝓕.vol X)) : 𝓕.Pure X :=
  ⟨x, x.over.isHull.eq_min (vol_nonneg x) h fun _ => by rw [vol_eq_low x] at h ⊢; exact hull_le_low x h⟩

theorem Rational.slow_pure (x : 𝓕.Rational X) :
    ∀ᶠ k in 𝓕.slow, (𝓕.scale k).Pure (fun n => X n ^ k n) ∧ (𝓕.scale k).vol (fun n => X n ^ k n) = 𝓕.vol X := by
  filter_upwards [x.up, slow_low x, slow_low_le_hull x.over] with k r e h
  exact ⟨pure_of_le r (by rwa [vol_eq_low r, e]), by rw [vol_eq_low r, e, vol_eq_low x]⟩

theorem _root_.SteinbergRankThree.Hodge.Variety.exists_volume {X : Sys Ω} (x : V.Finite X) : ∃ v, V.HasVolume X v := ⟨_, hasVolume_fixedVol x⟩

theorem pure_pow {𝓕 : Family V} {X : Sys Ω} {v t : ℝ} {m : ℕ → ℕ} (x : V.Finite X) (h : V.HasVolume X v) (l : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 t)) :
    𝓕.Pure (fun n => X ^ m n) ∧ 𝓕.vol (fun n => X ^ m n) = t ^ 2 * v :=
  have r := rational_pow x l; ⟨pure_of_le r (vol_eq_low r ▸ low_le_hull_pow x l), by rw [vol_eq_low r, low_pow_eq x l, fixedVol_eq x h]⟩

end SteinbergRankThree.Hodge.Family
