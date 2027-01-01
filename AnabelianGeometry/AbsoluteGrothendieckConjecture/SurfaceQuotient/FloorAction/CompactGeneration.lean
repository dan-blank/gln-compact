import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

instance ac_cptS (h : ℕ) : CompactSpace (padicIntMvPowerSeries p h) :=
  inferInstanceAs (CompactSpace ((Fin h →₀ ℕ) → ℤ_[p]))

instance ac_t2S (h : ℕ) : T2Space (padicIntMvPowerSeries p h) :=
  inferInstanceAs (T2Space ((Fin h →₀ ℕ) → ℤ_[p]))

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
