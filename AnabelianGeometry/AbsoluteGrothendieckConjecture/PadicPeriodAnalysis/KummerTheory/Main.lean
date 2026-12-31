import Mathlib
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.ExponentialEstimates
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolynomialGaussNorm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.ExponentialNonPower
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerAlgebraField
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscKummerField
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerLatticeQuotient
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerLemma
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.VariablesFromLinearForms

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

theorem expSecondOrderEstimate_thm (L : Type*) [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    (p : ℕ) : expSecondOrderEstimate L p := by
  intro hpr
  have := Fact.mk hpr
  exact expSecondOrderEstimate_of L hpr

theorem expNotPthPower_thm (F L : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] (p g : ℕ) :
    expNotPthPower F L p g := by
  intro hpr hF rh hrh φ hG f hf hlo hhi z
  have := Fact.mk hpr
  exact expNotPthPower_of hF rh hrh φ hG f hf hlo hhi z

theorem kummerTheoryPGroup_thm (L : Type*) [Field L] (p : ℕ) : kummerTheoryPGroup L p :=
  kummerTheoryPGroup_of L p

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
