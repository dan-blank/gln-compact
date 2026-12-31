import AnabelianGeometry.GrothendieckTeichmuller.Assembly.GrothendieckTeichmuller.Main
import AnabelianGeometry.TeichmullerForms.LGroup.SplitExtension
import AnabelianGeometry.TeichmullerForms.Ihara.Action


namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup

theorem iharaIsomorphism : IharaIsomorphism :=
  Ihara.iharaIsomorphism_of_surjective lGroupTheorem_holds
    ((Ihara.surjectiveForSomeMarking PadicSections.GrothendieckTeichmullerTheory.main).iharaValue lGroupTheorem_holds)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
