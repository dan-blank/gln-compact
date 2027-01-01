import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.CuspSections

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology Matrix
open AbsoluteGrothendieck.L0 hiding Good Ctx Arith IsMod Mod Pt Step Sym Tr GenusZeroDataExist ClassesOfPoint Lift ClassDuality DualityThetaCompatibility GenusZeroSectionGivesBlock KernelClassesInvariant
  StepsExist StepProperties Deep MultiplicityDrops FamilyContainsLevel TransportPreservesMultiplicity TransportsAndPairsExist NoUniversalUnramifiedNorm CofinalityStatement LevelEtaRankOne IsChow AbelRelationGenusZero ChowFormGenusZero OldEtaComponentsGrowthBound
open AbsoluteGrothendieck.TransportRankOne (latticeMapMatrix₂ iA)
open AbsoluteGrothendieck.TransportRankOne.Tra (inertiaConjEquiv κ_coe isCj_kappa isOpen_image_inertiaConjEquiv isOpen_preimage_inertiaConjEquiv isLocallyConstant_toZModPow_of_isHom₂ fin_castAdd_zero_eq₂ psh_eq psh_th continuous_padicInt_linearEquiv
  ab_conj_eq_of_isHom rowCombinationLinearMap vM_qM_padicInt_cast mapRescaleRingHom rescaleMap_es rescaleMap_C rescaleMap_X rescaleMap_injective rescaleMap_rescaleMap_symm hol_rescaleMap Th_map_rescaleMap coeff_rescaleMap
  onS_pshC onS_th_sub_one rankOneBaseCp_iota_eq₂ finrank_eq_of_semilinear_bijective hol_mulVec Th_mulVec_of_intertwines)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem bare0_of_bareQ₂ {d e R : ℕ} {act c up U T} {Q : Prop} (h : ClosedSurfaceClasses.IsFreeSenModuleWith p d e R act c up U T Q) :
    ClosedSurfaceClasses.IsFreeSenModule p d e R act c up U T := by
  obtain ⟨h1, H0, H1, n1, c', ⟨g0, g1, g2, g3, -⟩, s⟩ := h
  exact ⟨h1, H0, H1, n1, c', ⟨g0, g1, g2, g3, trivial⟩, s⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
