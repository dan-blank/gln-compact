import GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds

noncomputable section
namespace FormsAsCovers.Shear.Good
open CategoryTheory Limits Set RamanujanBound

variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {δ : C → ℝ} {E O T : C} {ξ c e : End E} {n : ℕ} {s ρ η κ τ Λ : ℝ}

structure IsRoof (ι : O ⟶ E) (ξ c e : End E) (n : ℕ) (η κ : ℝ) : Prop where
  mono : Mono ι
  unit : IsUnit ξ
  comm : Commute c ξ
  poly {T Y : C} (t : T ⟶ E) (p : E ⟶ Y) : (∀ j ≤ n, t ≫ (c ^ j : End E) ≫ p = 0) → t ≫ e ≫ p = 0
  cross : len E ≤ 2 * RamanujanBound.rank (ι ≫ e ≫ cokernel.π ι) + η
  spare : RamanujanBound.rank (ι ≫ (c * ξ : End E) ≫ cokernel.π ι) ≤ κ

structure IsStart (δ : C → ℝ) (ξ e : End E) (f : E ⟶ T) (n : ℕ) (s ρ τ : ℝ) : Prop where
  high : High δ (-(2 * s)) τ T
  low : Low δ (2 * s) τ (kernel f)
  tail {Q : C} (u : E ⟶ Q) : High δ (-s) (s * ρ) Q → RamanujanBound.rank (kernel.ι (orbit ξ f n) ≫ u) ≤ 9 * ρ
  cover {A Y : C} (a : A ⟶ E) (t : E ⟶ Y) : Low δ s (s * ρ) A → kernel.ι f ≫ t = 0 → kernel.ι f ≫ e ≫ t = 0 → RamanujanBound.rank (a ≫ t) ≤ 20 * ρ

namespace IsRoof
variable {ι : O ⟶ E} (R : IsRoof ι ξ c e n η κ) (add : IsAdditive δ) (hi : High δ (-Λ) (s * ρ) E) (lo : Low δ Λ (s * ρ) E)
  (d : 2 * δ O ≤ δ E + s * ρ) (hs : 0 < s) (hΛ : 2 * s ≤ Λ) (hη : Λ * η ≤ s * ρ)
include R add hi lo d hs hΛ hη

theorem tail {Z Q : C} (i : Z ⟶ cokernel ι) [Mono i] (z : Low δ (-(2 * s)) (s * ρ) Z) (k : T ⟶ E)
    (h : ∀ j ≤ n, k ≫ (c ^ j : End E) ≫ cokernel.π ι ≫ cokernel.π i = 0) (u : E ⟶ Q) (q : High δ (-s) (s * ρ) Q) : RamanujanBound.rank (k ≫ u) ≤ 9 * ρ := by
  have := R.mono
  let f := biprod.lift (cokernel.π ι) (e ≫ cokernel.π ι)
  have x := rank_frobenius ι f biprod.fst
  have y := rank_comp_le_left (ι ≫ f) biprod.snd
  rw [biprod.lift_fst, cokernel.condition, RamanujanBound.rank_zero, rank_of_epi (cokernel.π ι)] at x
  rw [Category.assoc, biprod.lift_snd] at y
  have l := Low.pullback (m := η) (z.ext (add.tilt _) (.biprod ..) z) add f (biprod.map i i) hi
    ((lo.quot (cokernel.π ι)).ext (add.tilt _) (.biprod ..) (lo.quot (cokernel.π ι))) (by rw [len_biprod]; linarith [R.cross])
  rw [← pullback.lift_fst_assoc (f := f) (g := biprod.map i i) k (biprod.lift (Abelian.monoLift i (k ≫ cokernel.π ι) (by simpa using h 0 (by simp)))
    (Abelian.monoLift i (k ≫ e ≫ cokernel.π ι) (by simpa using R.poly k _ h))) (by apply biprod.hom_ext <;> simp [f])]
  have := add.of_mono ι; have := add.biprod (cokernel ι) (cokernel ι)
  exact (rank_comp_le_right ..).trans (l.rank_le q _ (9 * ρ))

theorem cover {A B Y O' : C} (j : O' ⟶ O) [Mono j] (r : len O ≤ len O' + η) (d' : δ O' ≤ δ O + 2 * s * ρ) (a : A ⟶ E) (t : E ⟶ Y)
    (h : Low δ s (s * ρ) A) (b : High δ (2 * s) (s * ρ) B) (g : O' ⟶ B) (u v : B ⟶ Y) (hu : g ≫ u = j ≫ ι ≫ t) (hv : g ≫ v = j ≫ ι ≫ e ≫ t) :
    RamanujanBound.rank (a ≫ t) ≤ 17 * ρ + 3 * η := by
  have := R.mono
  let f := biprod.desc (j ≫ ι) (j ≫ ι ≫ e)
  have x := rank_frobenius biprod.inl f (cokernel.π ι)
  have y := rank_comp_le_right biprod.inr (f ≫ cokernel.π ι)
  simp only [f, biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc, cokernel.condition, comp_zero, RamanujanBound.rank_zero] at x y
  rw [rank_of_mono (j ≫ ι)] at x
  have z := rank_sylvester j (ι ≫ e ≫ cokernel.π ι)
  rw [rank_of_mono j] at z
  have l := h.pullback (m := 3 * η) add f a ((hi.sub (j ≫ ι)).ext (add.tilt _) (.biprod ..) (hi.sub (j ≫ ι))) lo (by rw [len_biprod]; linarith [R.cross])
  have k := rank_le_pullback f a (a ≫ t)
  rw [← pullback.condition_assoc, show f ≫ t = biprod.map g g ≫ biprod.desc u v by apply biprod.hom_ext' <;> simp [f, hu, hv], ← Category.assoc] at k
  have := add.biprod O' O'
  linarith [rank_comp_le_left (pullback.fst f a ≫ biprod.map g g) (biprod.desc u v), R.cross, rank_le_src (ι ≫ e ≫ cokernel.π ι),
    l.rank_le (b.ext (add.tilt _) (.biprod ..) b) (pullback.fst f a ≫ biprod.map g g) (17 * ρ)]

end IsRoof
end FormsAsCovers.Shear.Good
