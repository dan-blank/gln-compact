import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FormDecomposition.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.BaseLevel
import Mathlib.Topology.Algebra.ClopenNhdofOne
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.Saturation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CocycleSubgroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Cusp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBoundReduction.Orbits
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.TransferSum
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.TwistRestriction

namespace AbsoluteGrothendieck.W77
variable {p : ℕ} [Fact p.Prime]

theorem weightZeroOneDecomposition_holds (hI : In p) : WeightZeroOneDecomposition p :=
  FormDecomposition.weightZeroOneDecomposition_of_in₂ hI
theorem levelMatricesCocycle_holds (hI : In p) : LevelMatricesCocycle p :=
  NormBoundLevels.levelMatricesCocycle_of_in₂ hI
theorem stableStepChainsExist_holds (hI : In p) : StableStepChainsExist p :=
  Sc.sc_ScEx hI
theorem approximantFamilyExists_holds (hI : In p) : ApproximantFamilyExists p :=
  FamilyExistence₅.approximantFamilyExists_of_in₂ hI
theorem ancestorLimitsBaseLevel_holds (hI : In p) : AncestorLimitsBaseLevel p :=
  ClassesAtPoint.cl_B0 hI (weightZeroOneDecomposition_holds hI)
theorem pairsPermuteClasses_holds (hI : In p) : PairsPermuteClasses p :=
  ClassesAtPoint.pairsPermuteClasses₂ hI
theorem limitPointProperties_holds (hI : In p) : LimitPointProperties p :=
  LimitChowForm.limitPointProperties_holds₇ hI (weightZeroOneDecomposition_holds hI) (levelMatricesCocycle_holds hI) (ancestorLimitsBaseLevel_holds hI)
theorem visibleClassSumOnChains_holds (hI : In p) : VisibleClassSumOnChains p :=
  PointsOverBase.tt_TT hI (ancestorLimitsBaseLevel_holds hI) (limitPointProperties_holds hI)
theorem orbitCountBound_holds₄ (hI : In p) : OrbitCountBound p :=
  ChainCounting.orbitCountBound_of_pairsPermuteClasses₂ hI (levelMatricesCocycle_holds hI) (pairsPermuteClasses_holds hI) (ancestorLimitsBaseLevel_holds hI)
theorem freeness_holds₄ (hI : In p) : FreenessStatement p :=
  ChainCounting.freeness_of_limitSubgroupInProcyclic₇ hI (levelMatricesCocycle_holds hI) (pairsPermuteClasses_holds hI) (ancestorLimitsBaseLevel_holds hI) (limitPointProperties_holds hI)
    (StabilizerIndex.limitSubgroupInProcyclic_of_ancestorLimits hI (levelMatricesCocycle_holds hI) (approximantFamilyExists_holds hI) (ancestorLimitsBaseLevel_holds hI))
theorem towerProperty_holds₄ (hI : In p) : TowerProperty p :=
  TowerExistence.to_Tow hI (approximantFamilyExists_holds hI) (limitPointProperties_holds hI) (orbitCountBound_holds₄ hI)
theorem cuspCondition_holds₅ (hI : In p) : CuspCondition p :=
  Tw.tw_Cusp hI
theorem towerStabiliserGroup_holds (hI : In p) : TowerStabiliserGroup p :=
  Tw.towerStabiliserGroup_of_orbitCount hI (limitPointProperties_holds hI) (levelMatricesCocycle_holds hI) (orbitCountBound_holds₄ hI)
theorem classPeriodProperty_holds (hI : In p) : ClassPeriodProperty p :=
  ClassPeriods.classPeriodProperty_of_orbitCount hI (weightZeroOneDecomposition_holds hI) (levelMatricesCocycle_holds hI) (pairsPermuteClasses_holds hI) (ancestorLimitsBaseLevel_holds hI) (limitPointProperties_holds hI) (orbitCountBound_holds₄ hI) (towerStabiliserGroup_holds hI)
theorem branchPointsFinite_holds₂ (hI : In p) : RamificationLocusFinite p :=
  TowerRamification.branchPointsFinite_of_finiteRamifiedCentres hI (FiniteCentres.finiteRamifiedCentres_of_formBound hI (limitPointProperties_holds hI) (DiagonalCoordinateBound₂.diagonal_coordinate_bound hI (limitPointProperties_holds hI) (towerStabiliserGroup_holds hI)))
theorem towerFieldIsUnionOfCurveFields_holds (hI : In p) : TowerFieldIsUnionOfCurveFields p :=
  TowerMonotonicity.t2_T2 hI (limitPointProperties_holds hI) (towerStabiliserGroup_holds hI)
theorem visibleFormCombinationOfTowerForms_holds (hI : In p) : TowerFormsPoints.VisibleFormCombinationOfTowerForms p :=
  top_of hI (weightZeroOneDecomposition_holds hI) (stableStepChainsExist_holds hI) (approximantFamilyExists_holds hI) (ancestorLimitsBaseLevel_holds hI) (limitPointProperties_holds hI) (visibleClassSumOnChains_holds hI) (freeness_holds₄ hI) (towerProperty_holds₄ hI)
    (cuspCondition_holds₅ hI) (towerStabiliserGroup_holds hI) (classPeriodProperty_holds hI) (branchPointsFinite_holds₂ hI) (towerFieldIsUnionOfCurveFields_holds hI)

end AbsoluteGrothendieck.W77
