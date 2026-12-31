import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FromExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
variable (p : ℕ) [Fact p.Prime]

theorem closedSurface_JN_holds : ModuleJetsOfCycleJets p := ModuleJets.moduleJetsOfCycleJets_holds p
theorem closedSurface_existence : ClosedGroupDataExist p := th_Ex p (closedSurface_JN_holds p)
theorem closedSurface_transportPreservesMultiplicity : TransportPreservesMultiplicity p := transportPreservesMultiplicity_of_existence p (closedSurface_JN_holds p)
theorem closedSurface_transportsAndPairsExist : TransportsAndPairsExist p := th_Pair p (closedSurface_JN_holds p)
theorem closedSurface_stepsExist : StepsExist p := th_StepEx p (closedSurface_JN_holds p)
theorem familyContainsLevel_holds₂ : FamilyContainsLevel p := closedSurface_familyContainsLevel p (closedSurface_JN_holds p)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois
