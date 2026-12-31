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
omit na
end
end ProPGrothendieck.CurveTowers.C
