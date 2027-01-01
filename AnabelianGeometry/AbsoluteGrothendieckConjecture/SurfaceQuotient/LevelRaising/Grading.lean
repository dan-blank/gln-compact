import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.Substitution
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.GroupElements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem up_dvd_iff (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
