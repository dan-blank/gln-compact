import AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.Reductions
import AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.TruncatedExpansions.Main

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem truncatedExpansionsOfPresentation_holds : TruncatedExpansionsOfPresentation l :=
  TauH_of l (twistSubOneRaisesOrder_holds l) (groupLikeDeformedCoproduct_holds l) (filteredAlgebraMapExists_holds l) (filteredAlgebraMapsAgree_holds l) (pGroupEmbedsUnipotentUnits_holds l)
theorem magnus_surfaceGroupLeadingForms_holds : SurfaceGroupMagnusLeadingForms l := Mag_of l (surfaceGroupHnnPresentation_holds l) (truncatedExpansionsOfPresentation_holds l) (noNegativeWeightOfEigenbases_holds₂ l)
theorem invariantCentralNonProcyclic_holds : InvariantCentralNonProcyclic l :=
  FormO_of l (surfaceGroupHnnPresentation_holds l) (magnus_surfaceGroupLeadingForms_holds l) (invariantCentralSubgroupOfLeadingForms_holds l) (existsCompleteCurveInstance_holds₇ l) (nonProcyclicMeetsCommutator_holds l)
end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
