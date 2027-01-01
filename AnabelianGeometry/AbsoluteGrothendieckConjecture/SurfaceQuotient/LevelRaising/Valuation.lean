import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Grading
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.CharP.Lemmas

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem up_th_add {h : ℕ} (a b : Fin h → ℤ_[p]) : th p (a + b) = th p a * th p b :=
  DeterminantFactorization.IntegralLogarithm₃.grp_add_eq_mul (p := p) a b

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
