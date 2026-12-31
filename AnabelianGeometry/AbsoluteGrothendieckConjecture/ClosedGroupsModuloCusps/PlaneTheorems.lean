import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.ClassTheorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClosedGroupStep
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.SplittingTheorem
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.GradedMatrixComparison.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
variable (p : ℕ) [Fact p.Prime]

theorem comparison_holds : Cmp_Cut p := GradedMatrixComparison.cm_main p
theorem up_kernelClassesInvariant_holds : Up.L0.KernelClassesInvariant p :=
  EigensectionInduction.kernelClassesInvariant_of_gradedSenMatrixExists p (up_existence_statement_holds p) (up_gradedSenMatrixExists_holds p) (up_classesOfPoint_holds p) (marking_statement_holds p) (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p)
theorem kernelClassesInvariant_holds₂ : L0.KernelClassesInvariant p :=
  EigensectionInduction.kernelClassesInvariant_of_eig0 p (up_existence_statement_holds p) (up_gradedSenMatrixExists_holds p) (up_classesOfPoint_holds p) (marking_statement_holds p) (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p)
theorem stepProperties_holds₃ : L0.StepProperties p := EigensectionInduction.closed_group_step p (up_existence_statement_holds p) (up_gradedSenMatrixExists_holds p) (up_classesOfPoint_holds p) (marking_statement_holds p)
  (data_statement_holds p) (comparison_holds p) (UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p) (classesOfPoint_holds p) (cuspStatement_holds₃ p) (eigensectionDictionary_holds p)
theorem translate_classes_holds : Up.L0.TranslatesHaveSameClasses p := by
  apply EigensectionInduction.classes_on_translates_eq
  exacts [up_existence_statement_holds p, up_gradedSenMatrixExists_holds p, marking_statement_holds p, data_statement_holds p, comparison_holds p, UnconditionalSenOperator.senEigenvalueOfCoboundaryTwist_holds p]
theorem moduloCusps_planeSplitting_holds : Up.ConstantClassPlane.PlaneSplittingModCuspVector p := PlaneSplitting.planeSplittingImplication_holds p (data_statement_holds p) (generic_statement_holds p) (closedSurfaceClasses_L1 p) (closedSurfaceClasses_S p) (moduloCusps_boundedConnection_holds p)
  (closedSurfaceClasses_E0 p) (moduloCusps_Ln_holds p) (bound_statement_holds p)

end AbsoluteGrothendieck.ClosedSurfaceClasses
