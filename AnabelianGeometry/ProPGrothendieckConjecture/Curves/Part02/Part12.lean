import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField Finset ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {a b : F} {r : ℝ}
include na
theorem c5_ad (h : v a ≤ r) (k : v b ≤ r) : v (a + b) ≤ r := (na a b).trans (max_le h k)
theorem val_sub_le_of_le (h : v a ≤ r) (k : v b ≤ r) : v (a - b) ≤ r := by rw [sub_eq_add_neg]; exact c5_ad na h (by rwa [v.map_neg])
theorem val_add_lt_of_lt (h : v a < r) (k : v b < r) : v (a + b) < r := (na a b).trans_lt (max_lt h k)
theorem c5_v1 {n : ℕ} (n0 : n ≠ 0) (h : v (a ^ n - b) ≤ 1) (o : v b ≤ 1) : v a ≤ 1 := by
  have := c5_ad na h o
  rwa [sub_add_cancel, map_pow, pow_le_one_iff_of_nonneg (v.nonneg _) n0] at this
omit na
theorem c5_w1 [Algebra (Qb p) F] (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {W} (P : IsSpecialFibrePoint₂ p v W) {n : ℕ} (n0 : n ≠ 0) (h : v (a ^ n - b) < 1) (o : W.valuation b = 1) {c : Qb p}
    (k : W.valuation (a - algebraMap _ _ c) < 1) : ‖c‖ = 1 := by
  have := W.valuation.map_eq_of_sub_lt (o ▸ a1_small P h)
  rw [o, map_pow, pow_eq_one_iff_left n0] at this
  rw [← vc, a1_unit P ((W.valuation.map_eq_of_sub_lt (by rwa [this, Valuation.map_sub_swap])).trans this)]
end
end ProPGrothendieck.CurveTowers.C
