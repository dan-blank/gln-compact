import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Grading
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ci_dvd {h : ℕ} (a : ℤ_[p]) (y : padicIntMvPowerSeries p h) (hy : ∀ I, a ∣ coeff I y) : C a ∣ y := by
  choose c hc using hy
  exact ⟨c, MvPowerSeries.ext fun I => (hc I).trans (coeff_C_mul I c a).symm⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
