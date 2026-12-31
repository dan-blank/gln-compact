import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.NonsplitExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneTheorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.ExistenceTheorems

namespace AbsoluteGrothendieck.LocalTheoremFromWeights₂
open AbsoluteGrothendieck.ClosedSurfaceClasses AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
variable (p : ℕ) [Fact p.Prime]

theorem wf_In : In p :=
  ⟨closedModCusps_Ex p, classesOfPoint_holds p, cuspStatement_holds₃ p, kernelClassesInvariant_holds₂ p, stepProperties_holds₃ p, closedModCusps_one p, eigensectionDictionary_holds p, up_existence_statement_holds p, up_classesOfPoint_holds p,
    up_kernelClassesInvariant_holds p, up_gradedSenMatrixExists_holds p, translate_classes_holds p, moduloCusps_planeSplitting_holds p⟩
theorem localTheoremNonsplitExtension_holds₂ : LocalTheoremForExtension p := localTheoremNonsplitExtension_holds (wf_In p)
theorem localTheoremClosedSurfaceGroup_holds₃ : LocalTheoremClosedSurfaceGroup p := localTheoremClosedSurfaceGroup_holds (wf_In p)

end AbsoluteGrothendieck.LocalTheoremFromWeights₂
