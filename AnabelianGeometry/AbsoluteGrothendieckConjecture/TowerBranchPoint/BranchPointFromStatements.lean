import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointDeduction.LargerGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.BlockLimit
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.ScaledPointExponents
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.CoordinatesAtZero
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.LeadingForms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.CuspClassesAtPoints
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.IteratedUltrafilter
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TwoScaleZeros.TwoScales
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.OpenStabilizers
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.ScalingFactor
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.EmbeddingLimit
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.LimitPoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.SumLimits
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointDeduction.PlaceCase
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.ConjugateCuspidalPlace
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.FullLatticeStep
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.MarkedSystem
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.TowerAlgebraicElements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.CuspValueLemmas
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.KernelChains
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.LatticeMapFromKernels
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormDescent
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.Span
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.CuspSeparationLemmas
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Multiplicities.KernelIndex
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Multiplicities.ClassCount
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.CoverMultiplicities.ScaledModule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DepthZeroSteps.DividedLattices
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DepthZeroSteps.QuotientLatticePoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.GaloisOpenSubgroups
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Multiplicities.Composition
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.ConjugateCocycles
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ConjugateSectionClasses

namespace AbsoluteGrothendieck.W82
variable (p : ℕ) [Fact p.Prime]

theorem pointClassEigensectionValues_holds_of_hypotheses (h : In p) : PointClassEigensectionValues p := BranchPointDeduction.pointClassEigensectionValues_of_hypotheses h
theorem pointFormValueAtZero_holds_of_hypotheses (h : In p) : PointFormValueAtZero p := Ff.pointFormValueAtZero_of_hypotheses h
theorem zeros_limit_of_hypotheses (h : In p) : ThirdPartStatement p := Ff.zeros_limit_of_placeCase h fun _ _ T _ _ _ _ s _ _ _ _ => BranchPointDeduction.tendsto_coordinates_zero_and_valuation_lt h T s
theorem ultrafilterTowerDatumConstant_of_hypotheses (h : In p) : UltrafilterTowerDatumConstant p := Eg.ultrafilterTowerDatumConstant_of_in₂ h
theorem limitClassHasPlaceCocycle_holds_of_hypotheses (h : In p) : LimitClassHasPlaceCocycle p := Ls.limitClassHasPlaceCocycle_of_hypotheses h
theorem weightOneFormsAlgebraicAtCusps_holds_of_hypotheses (h : In p) : WeightOneFormsAlgebraicAtCusps p := Md.weightOneFormsAlgebraicAtCusps_of_hypotheses h
theorem chainOpenNormalCofinal_holds_of_hypotheses (h : In p) : ChainOpenNormalCofinal p := Md.chainOpenNormalCofinal_of_hypotheses h
theorem totalMultiplicityOverClass_of_hypotheses (h : In p) : TotalMultiplicityOverClass p := Mu.mu_main p h
theorem vanishingCuspClass_of_hypotheses (h : In p) : VanishingCuspClass p := Eg.vanishingCuspClass_of_in₂ h
theorem w82_flatSystemExists (h : In p) : CuspKillingLatticeExists p := Md.cuspKillingLatticeExists_of_hypotheses h
theorem depthZeroStepCuspValues_of_hypotheses (h : In p) : DepthZeroStepCuspValues p := Eg.depthZeroStepCuspValues_of_in₂ h
theorem levelGenusAndPoints_of_hypotheses (h : In p) : LevelStatement p := Eg.levelGenusAndPoints_of_in₂ h
theorem towerEnlargementToStabilizer_of_hypotheses (h : In p) : TowerEnlargementToStabilizer p := En.towerEnlargementToStabilizer_of_in₂ p h
theorem conjugate_zero_classes_ne_of_hypotheses (h : In p) : AuxiliaryStatement p := Ls.conjugate_zero_classes_ne_of_chain h (chainOpenNormalCofinal_holds_of_hypotheses p h)
theorem cuspidalStabilizerNormalizes_of_hypotheses (h : In p) : NormStatement p := CuspGroupNormaliser.no_main h (Md.exists_forms_separating_cusps₂ h)
theorem cuspidalPlaceLimitOfZeros_of_hypotheses (h : In p) : CuspidalPlaceLimitOfZeros p := NearCuspidalPlace.cuspidalPlaceLimitOfZeros_of_statements h (weightOneFormsAlgebraicAtCusps_holds_of_hypotheses p h) (limitClassHasPlaceCocycle_holds_of_hypotheses p h) (cuspidalStabilizerNormalizes_of_hypotheses p h)
theorem cuspidalPlaceFixedByCuspGroup_of_hypotheses (h : In p) : CuspidalPlaceFixedByCuspGroup p := En.cuspidalPlaceFixedByCuspGroup_of_limitOfZeros₂ h (cuspidalPlaceLimitOfZeros_of_hypotheses p h)
theorem classHasFormOfTowerZero_of_visibleClassFromTower₂ (h : In p) (hc : VisibleClassFromTower p) : ClassHasFormOfTowerZero p :=
  CommonTower₂.classHasFormOfTowerZero_of_statements h hc (pointFormValueAtZero_holds_of_hypotheses p h) (ultrafilterTowerDatumConstant_of_hypotheses p h) (zeros_limit_of_hypotheses p h) (towerEnlargementToStabilizer_of_hypotheses p h)
theorem placeOverCuspClass_of_visibleClassFromTower₂ (h : In p) (hc : VisibleClassFromTower p) : PlaceOverCuspClass p :=
  CommonTower₂.gt_g2 h (classHasFormOfTowerZero_of_visibleClassFromTower₂ p h hc) (pointFormValueAtZero_holds_of_hypotheses p h) (ultrafilterTowerDatumConstant_of_hypotheses p h) (zeros_limit_of_hypotheses p h) (pointClassEigensectionValues_holds_of_hypotheses p h) (limitClassHasPlaceCocycle_holds_of_hypotheses p h) (depthZeroStepCuspValues_of_hypotheses p h)
    (levelGenusAndPoints_of_hypotheses p h) (vanishingCuspClass_of_hypotheses p h)
theorem exhaustionAtOneLevel_of_hypotheses (h : In p) : ExhaustionAtOneLevel p :=
  G3.exhaustionAtOneLevel_of_statements h (pointFormValueAtZero_holds_of_hypotheses p h) (zeros_limit_of_hypotheses p h) (pointClassEigensectionValues_holds_of_hypotheses p h) (limitClassHasPlaceCocycle_holds_of_hypotheses p h) (conjugate_zero_classes_ne_of_hypotheses p h) (weightOneFormsAlgebraicAtCusps_holds_of_hypotheses p h) (chainOpenNormalCofinal_holds_of_hypotheses p h)
    (totalMultiplicityOverClass_of_hypotheses p h) (vanishingCuspClass_of_hypotheses p h) (w82_flatSystemExists p h)
theorem towerBranchPoint_implication : TowerHasBranchPointOfVisibleClass p := fun h hc =>
  BranchPointDeduction.towerHasBranchPoint_of_statements h (chainOpenNormalCofinal_holds_of_hypotheses p h) (placeOverCuspClass_of_visibleClassFromTower₂ p h hc) (exhaustionAtOneLevel_of_hypotheses p h) (cuspidalPlaceFixedByCuspGroup_of_hypotheses p h)

end AbsoluteGrothendieck.W82
