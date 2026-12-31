import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.TensorInduction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.Conclusion
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedUniformWeights.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.CycleJetsQuotient
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Assembly.CocycleTwist
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Defs

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.T0
variable (p : ℕ) [Fact p.Prime]

theorem freeQuotientIsSurfaceGroup_holds₂ : FreeQuotientIsSurfaceGroup p := HasFoxDerivativePresentation.freeQuotientIsSurfaceGroup_holds p
theorem w98_Fox : Fox_Cut p := HasFoxDerivativePresentation.foxDerivativesOfRelator_holds p
theorem trivial_module_mem_thick_class_holds : Ten_Cut p := TensorInduction₃.trivial_module_mem_thick_class p
theorem w98_Sig : Sig_Cut p := TateGroupBound.tate_group_bound p
theorem familyAlmostInvariantElements_holds₂ : AuxiliaryStatement₂ p := Core.familyAlmostInvariantElements_of_tensor_induction p (w98_Fox p) (trivial_module_mem_thick_class_holds p) (w98_Sig p)
theorem w98_Nrm : Nrm_Cut p := NormMap₂.nr_main p
theorem w98_Core : Core_Cut p := Core.co_main p
theorem demushkin_surfaceQuotientGenus_holds₂ : DemushkinSurfaceQuotientGenus p := DemushkinWeights.surfaceQuotientGenus_holds p
theorem finalReductionOfTower_holds : FinalReductionOfTower p := DemushkinWeights.finalReductionOfTower_of_surfaceQuotientGenus p (demushkin_surfaceQuotientGenus_holds₂ p) (w98_Core p) (familyAlmostInvariantElements_holds₂ p) (w98_Nrm p)
theorem fullTowerIsCurveTower_holds : FullTowerIsCurveTower p :=
  finalReductionOfTower_holds p (WeightTowerSplitting.Sub.openSubgroupInheritsHypotheses_holds₂ p) (WeightTowerSplitting.Sub.weightSetSymmetric_holds p) (WeightTowerSplitting.SplittingTower₂.tw_Tow p (WeightTowerSplitting.Sub.openSubgroupInheritsHypotheses_holds₂ p) (WeightTowerSplitting.Sub.weightSetSymmetric_holds p))
theorem w98_CapU : CappedGroupUniformWeights p := CapU.cappedGroupUniformWeights_holds p
theorem conditionPassesToQuotients_eigenbases : ConditionPassesToQuotients p (c1 p) := Jet.cycleJetCondition_passesToQuotients p
theorem w98_OR : PassesToOpenSubgroups₂ p (c1 p) := Jet.cycleJetCondition_passesToOpenSubgroups p
theorem weightCondition_of_theoremUnderCondition (J : ActionCondition₂ p) (hD : DemushkinAllQuotientsSurfaceGroups p) (hT : TheoremUnderCondition p J) : WcP p J :=
  UniformWeightsAssembly.WcP_of_TP_of_weightSetSymmetric p J (WeightTowerSplitting.Sub.weightSetSymmetric_holds p) (fullTowerIsCurveTower_holds p) hD hT
theorem capping_eigenbases_of_weightCondition (hW : WcP p (c1 p)) : CappingForCondition p (c1 p) := UniformWeightsAssembly.cappingForCondition_of_passesToQuotients p _ (w98_CapU p) (conditionPassesToQuotients_eigenbases p) (w98_OR p) hW
end AbsoluteGrothendieck.UniformWeights
