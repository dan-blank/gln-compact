import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Results
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois
variable (p : ℕ) [Fact p.Prime]

theorem classHypotheses_holds : ClassHypotheses p :=
  ⟨closedSurface_existence p, closedSurface_classesOfPoint p, cuspStatement_holds₂ p, closedSurface_kernelClassesInvariant p, closedSurface_stepsExist p, closedSurface_stepProperties p, familyContainsLevel_holds₂ p, closedSurface_transportPreservesMultiplicity p, closedSurface_transportsAndPairsExist p,
    closedSurface_etaComponentsGrowthBound p, Up.up_Ex p, Up.markedGroups_classesOfPoint p⟩
theorem closed_surface_point_statement_holds : SectionGivesBlock p := completeCurveLocalTheorem_Pt (classHypotheses_holds p)
end AbsoluteGrothendieck.CompleteCurveLocalTheorem
