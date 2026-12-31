import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.FreeCoverLift.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.MagnusBasis.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.WeightOneNotAlone.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.CharacterFromWeights
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.NodalTheorems.Alternatives
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.InnerExtensions.Main

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights
variable (p : ℕ) [Fact p.Prime]

theorem inertiaStableLineFixed_holds : InertiaStableLineFixed p := Adm.adm_main p
theorem freeCoverLift_holds : Lift_Cut p := FreeCoverLift.action_lifts_to_free_cover p
theorem characterOnH2FromWeights_Nrm : Nrm_Cut p := MagnusBasis.nr_main p
theorem vertexKernelSecondStep_holds₃ : VertexKernelSecondStep p := AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone.tw_main p (freeCoverLift_holds p) (characterOnH2FromWeights_Nrm p)
theorem chiOnH2IffWeightCondition_holds : H2ConditionOpenSubgroup p := SecondHomologyWeight.wt_H2 p (inertiaStableLineFixed_holds p) (vertexKernelSecondStep_holds₃ p)
theorem inertiaChiOnH2Iff_holds : InertiaChiOnH2Iff p := NodalTheorems.ex_h2i (chiOnH2IffWeightCondition_holds p)
theorem circleGivesWeightCondition_holds : CircleGivesWeightCondition p := NodalTheorems.ex_circ (inertiaChiOnH2Iff_holds p)
theorem treeFromWeightsAndNode_holds : TreeFromWeightsAndNode p := NodalTheorems.ex_tree (inertiaChiOnH2Iff_holds p)
theorem circleGivesChiOnOpenNormal_holds : CircleGivesChiOnOpenNormal p := NodalTheorems.circleGivesChiOnOpenNormal_of_circle_weight (circleGivesWeightCondition_holds p)
theorem weightedExtensionsExist_holds : WeightedExtensionsExist p := AbsoluteGrothendieck.CharacterOnH2FromWeights.InnerExtensions.is_main (inertiaChiOnH2Iff_holds p) (circleGivesWeightCondition_holds p)
theorem profiniteInertiaChiOnH2Iff_holds : ProfiniteInertiaChiOnH2Iff p := NodalTheorems.ex_h2a (inertiaChiOnH2Iff_holds p)
theorem equivalenceWithoutWeights_of_completeCurveLocalTheorem (h : CompleteCurveLocalTheoremFromWeights p) : EquivalenceWithoutWeights p := NodalTheorems.equivalenceWithoutWeights_of_local_theorem (inertiaChiOnH2Iff_holds p) h
theorem EitherN_of (h : CompleteCurveLocalTheoremFromWeights p) : SmoothXorCofinalNodes p := NodalTheorems.smoothXorCofinalNodes_of_equivalenceWithoutWeights (equivalenceWithoutWeights_of_completeCurveLocalTheorem p h)
theorem EitherO_of (h : CompleteCurveLocalTheoremFromWeights p) : SmoothXorGraphFromOpenChi p := NodalTheorems.smoothXorGraphFromOpenChi_of_smoothXorCofinalNodes (profiniteInertiaChiOnH2Iff_holds p) (EitherN_of p h)
theorem H2E_of (h : CompleteCurveLocalTheoremFromWeights p) : GlobalChiOnH2FromWeights p := NodalTheorems.ex_h2e h

end AbsoluteGrothendieck.CharacterOnH2FromWeights
