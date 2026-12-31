import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.Reductions
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CoordinateInverse
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.Tilt.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TiltFrame.AlgebraicallyClosed
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TiltFrame.Frame
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FrameLattice.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasse.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasseDecomposition.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveIntegrality.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LeafFromCurvesAndDiscs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Main

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.UltrametricPolydiscs

variable (p : ℕ) [Fact p.Prime]

theorem logCoeffVectorsExistence_of_frameExistence (hF : FrameExistence p) : LogCoeffVectorsExistence p :=
  logCoeffVectorsExistence_of_artinHasse p (tiltExistence_holds p) (tiltIsAlgClosed_holds p) (tiltModulesFree_holds p) (tiltFrameExistence_holds p) (latticeStatement_holds p) (artinHasseIntegrality_holds₂ p) (artinHasseCurveStep_holds p)
    (artinHasseCoeffIntegrality_holds p) hF

theorem curveLogarithmExistence_of_frameExistence (hF : FrameExistence p) : CurveLogarithmExistence p := curveOfCoeffVectors_holds p (logCoeffVectorsExistence_of_frameExistence p hF)

theorem curveLogarithmExistence_holds : CurveLogarithmExistence p := curveLogarithmExistence_of_frameExistence p (AbsoluteGrothendieck.WittFrames.frameExistence_holds₂ p)

theorem leafExists_holds : LeafExists p := leafExists_of_curveLogarithm_of_residueDiscPlaces p (curveLogarithmExistence_holds p) (residueDiscPlaces_holds p)

def LeafExistenceOverBase : Prop :=
  ∀ (Fr : AbsoluteGrothendieck.GaussPointSenTheory.Stmt.completeAlgClosedFieldWithAction p) (S : AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base p Fr.Cp Fr.G), AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Norm S →
    S.sDom → AbsoluteGrothendieck.GaussPointSenTheory.Stmt.scholzeWeinsteinLeafExists S

theorem leafExistenceOverBase_holds : LeafExistenceOverBase p := leafExists_holds p

end AbsoluteGrothendieck.TiltCurvesLeaf
