import AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.UnitPartRelation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.FactorialNorms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.Representation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Decomposition.FullRankPoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslationInvariance

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

theorem gaussFieldComponentBound_holds {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) : gaussFieldComponentBound S := fun hW _ =>
  AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A.componentDecompositionBound_of S (AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A.groupRingComponentBound_thm (S := S) AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationInvariance₂.small_translation_preserves_norm) hW

end AbsoluteGrothendieck.UniformSenBounds.Core
