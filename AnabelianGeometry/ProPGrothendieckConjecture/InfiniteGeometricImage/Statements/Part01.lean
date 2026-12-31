import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part06

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Matrix
open scoped Kronecker Pointwise
section
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (t : X.Ω) (B : Set (Qb p)) {n : ℕ} (ρ : X.Au → Matrix (Fin n) (Fin n) ℤ_[p])
abbrev cx (s : X.Au) : Matrix (Fin n) (Fin n) ℂ_[p] := (ρ s).map (zC p)
def LiesOverDiscRim (w : AbsoluteValue X.Ω ℝ) : Prop := IsNonarchimedean w ∧ (∀ a, w (X.c a) = ‖a‖) ∧ ∃ z r : Qb p, r ≠ 0 ∧ ∀ a, w (t - X.c a) = max ‖r‖ ‖a - z‖
end
end ProPGrothendieck.SO.G
