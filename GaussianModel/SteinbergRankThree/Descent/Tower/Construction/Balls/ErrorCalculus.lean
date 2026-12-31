import GaussianModel.RankTwo.Multipliers.Balls.ErrorRules
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.Divisor.Main

namespace RankTwoForms.Origin₃
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass

variable {K K' L M : Ground} (O : Origin₃ K) (z : Centre K L) (B : Ball) (u : ℕ → ℕ) {X Y : ℕ → SubsystemClass (Fun L.k)} {P Q : ℕ → Sys (Fun K.k)}
  {C C' N N' A A' : ℕ → (Fun L.k).Sub Unit} {σ θ : ℝ}

theorem tendsto_error (x : L.OverSub X) : Tendsto (fun n => (O.spot z B (u n)).share (X n)) (hyperfilter ℕ) (𝓝 (O.error z B u X)) :=
  tendsto_nhds_limUnder (Balls.exists_tendsto (x.mono fun _ x => ⟨Spot.share_nonneg .., Spot.share_le_one _ x⟩))

theorem error_nonneg (x : L.OverSub X) : 0 ≤ O.error z B u X := ge_of_tendsto' (O.tendsto_error z B u x) fun _ => Spot.share_nonneg ..

theorem error_le (x : L.OverSub X) (h : Tendsto (fun n => (X n).share) (hyperfilter ℕ) (𝓝 σ)) : O.error z B u X ≤ σ :=
  le_of_tendsto_of_tendsto (O.tendsto_error z B u x) h (x.mono fun _ => Spot.share_le _)

theorem error_le_one (x : L.OverSub X) : O.error z B u X ≤ 1 := le_of_tendsto (O.tendsto_error z B u x) (x.mono fun _ => Spot.share_le_one _)

theorem error_mono (x : L.OverSub X) (y : L.OverSub Y) (l : ∀ᶠ n in hyperfilter ℕ, X n ≤ Y n) : O.error z B u X ≤ O.error z B u Y :=
  le_of_tendsto_of_tendsto (O.tendsto_error z B u x) (O.tendsto_error z B u y) (by filter_upwards [x, y, l] with n using Spot.share_mono _)

theorem error_add_le (x : L.OverSub X) (y : L.OverSub Y) : O.error z B u (X + Y) ≤ O.error z B u X + O.error z B u Y :=
  have t {X} := O.tendsto_error z B u (X := X)
  le_of_tendsto_of_tendsto (t (y.mp (x.mono fun _ => .add))) ((t x).add (t y))
    (y.mp (x.mono fun _ x y => le_of_add_le_of_nonneg_left (Spot.share_add_le _ x y) (Spot.share_nonneg ..)))

theorem error_restrict (z : Centre K' L) (f : K.Hom K') (_ : L.OverSub X) : O.error (z.restrict f) B u X = (O.map f).error z B u X := by
  have a : O.rest (z.restrict f) B = (O.map f).rest z B := by
    rw [rest, rest, divisor_restrict, prod_map, Balls.cls_map f (O.fixed_prod _), ← Ground.Hom.cl_comp]; rfl
  exact congrArg (limUnder _) (funext fun n => congrArg₂ (fun ξ H => (L.S.exact ξ (L.S.complete H)).share (X n)) a (O.hamming_restrict B _ z f))

variable {O B} in
theorem Proper.isExact (h : O.Proper B) (n) : L.S.IsExact (O.rest z B) (O.ideal z B n) (O.spot z B n) := (O.isIdeal z B n).isExact (h.nef_rest z)

end RankTwoForms.Origin₃
