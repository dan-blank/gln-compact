import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.UnconditionalResults
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNodeTheorems

namespace AbsoluteGrothendieck.LocalTheoremCompleteCurves₂
variable (p : ℕ) [Fact p.Prime]

theorem completeCurve_InN : ClosedSurfaceTowers.N.In p := ⟨ClosedSurfaceGroupGalois.closedSurface_existence p, ClosedSurfaceGroupGalois.closedSurface_classesOfPoint p, CompleteCurveLocalTheorem.closed_surface_point_statement_holds p⟩
theorem smoothCurveGroupNoNode_of_nodeGivesBranchPoint (h : ClosedSurfaceTowers.N.NodalStatement p) : ClosedSurfaceTowers.N.SmoothCurveGroupNoNode p := ClosedSurfaceTowers.N.complete_curve_noNode p (completeCurve_InN p) h
end AbsoluteGrothendieck.LocalTheoremCompleteCurves₂
