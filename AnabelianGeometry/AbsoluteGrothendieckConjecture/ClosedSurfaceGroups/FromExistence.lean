import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.PointClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.CuspChains
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.SublatticeModule.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspClasses.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupSteps.CuspKernelMatrix
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupSteps.EtaGrowthBound
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Clusters.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.TransportInvariants
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.TorsionPointValues
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.FirstOrderVanishing
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Existence.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspCover.MarkedGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspCover.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.OpenSubgroups
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.StepExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.TransportClusters

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
variable (p : ℕ) [Fact p.Prime]

theorem cuspStatement_holds₂ : CuspStatement p := CuspSections.cuspStatement_holds
theorem closedSurface_classesOfPoint : ClassesOfPoint p := CuspSections.classesOfPoint_closed_surface
theorem closedSurface_classDuality : ClassDuality p := Du.classDuality_of_cuspStatement p (cuspStatement_holds₂ p)
theorem closedSurface_kernelClassesInvariant : KernelClassesInvariant p := SublatticeModule.is_Iso p (cuspStatement_holds₂ p)
theorem closedSurface_etaComponentsGrowthBound : OldEtaComponentsGrowthBound p := ClosedGroupSteps.sc_HI_top p
theorem closedSurface_stepProperties : StepProperties p := Clusters₂.cl_main (closedSurface_classesOfPoint p) (cuspStatement_holds₂ p) (ClosedGroupSteps.cusp_values_eq_matrix_kernel p) (SublatticeModule.sublattice_module_classes_iso p)
  (CuspClasses₂.cuspClassesNearAlongStep_of_hyps (cuspStatement_holds₂ p) (closedSurface_kernelClassesInvariant p) (closedSurface_classesOfPoint p))

variable (hN : ModuleJetsOfCycleJets p)
include hN
theorem th_Ex : ClosedGroupDataExist p := Ey.groups_modules_points_exist (OneCuspCover.exists_one_cusp_marked_group p) (CycleJets.open_subgroup_closed_surface_group p) (CycleJets.cycleJetsHodgeTate_holds p) hN (OneCuspCover.goodOfJetsHodgeTate_holds p)
theorem th_One : OneCaseStatement p := CycleJets.oneCuspOpenSubgroup_of_moduleJets p hN
theorem transportPreservesMultiplicity_of_existence : TransportPreservesMultiplicity p := Tr.closedTransport_preserves_multiplicity (th_Ex p hN) (closedSurface_classesOfPoint p) (cuspStatement_holds₂ p)
theorem transportMatrixModCusps_of_existence : TransportMatrixModCusps p := Tr.transportMatrixModCusps_holds₂ (th_Ex p hN) (closedSurface_classesOfPoint p) (cuspStatement_holds₂ p)
theorem th_Pair : TransportsAndPairsExist p :=
  TransportRankOne.Pair.transports_and_pairs_exist_of_inputs p (th_Ex p hN) (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) (closedSurface_classesOfPoint p) (closedSurface_stepProperties p) AbsoluteGrothendieck.GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂ (transportPreservesMultiplicity_of_existence p hN)
theorem th_StepEx : StepsExist p := W72.stepsExist_of_existence p (th_Ex p hN) (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) (th_Pair p hN)
theorem closedSurface_familyContainsLevel : FamilyContainsLevel p := Ce.familyContainsLevel_of_stepProperties p (th_Ex p hN) (closedSurface_classesOfPoint p) (cuspStatement_holds₂ p) (closedSurface_classDuality p) (th_One p hN)
  (th_Pair p hN) (transportPreservesMultiplicity_of_existence p hN) (transportMatrixModCusps_of_existence p hN) (closedSurface_stepProperties p)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois
