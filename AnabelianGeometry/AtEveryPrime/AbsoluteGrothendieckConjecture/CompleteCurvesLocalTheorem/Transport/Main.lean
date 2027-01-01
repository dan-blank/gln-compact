import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.Main
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.EigensectionTransport
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.EtaTransport

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology Matrix
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime GenusZeroDataExistAtEveryPrime ClassesOfPointAtEveryPrime LiftAtEveryPrime ClassDualityAtEveryPrime DualityThetaCompatibilityAtEveryPrime GenusZeroSectionGivesBlockAtEveryPrime KernelClassesInvariantAtEveryPrime
  StepsExistAtEveryPrime StepPropertiesAtEveryPrime DeepAtEveryPrime MultiplicityDropsAtEveryPrime FamilyContainsLevelAtEveryPrime TransportPreservesMultiplicityAtEveryPrime TransportsAndPairsExistAtEveryPrime NoUniversalUnramifiedNormAtEveryPrime CofinalityStatementAtEveryPrime LevelEtaRankOneAtEveryPrime IsChowAtEveryPrime AbelRelationGenusZeroAtEveryPrime ChowFormGenusZeroAtEveryPrime OldEtaComponentsGrowthBoundAtEveryPrime
open AbsoluteGrothendieck.TransportRankOne (latticeMapMatrix₂ iA)
open AbsoluteGrothendieck.TransportRankOne.Tra (inertiaConjEquiv κ_coe isCj_kappa isOpen_image_inertiaConjEquiv isOpen_preimage_inertiaConjEquiv isLocallyConstant_toZModPow_of_isHom₂ fin_castAdd_zero_eq₂ psh_eq psh_th continuous_padicInt_linearEquiv
  ab_conj_eq_of_isHom rowCombinationLinearMap vM_qM_padicInt_cast mapRescaleRingHom rescaleMap_es rescaleMap_C rescaleMap_X rescaleMap_injective rescaleMap_rescaleMap_symm hol_rescaleMap Th_map_rescaleMap coeff_rescaleMap
  onS_pshC onS_th_sub_one rankOneBaseCp_iota_eq₂ finrank_eq_of_semilinear_bijective hol_mulVec Th_mulVec_of_intertwines)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def tr_J_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (Ψ : AddChar M.B z.G.CC → Prop) (x : z.G.CC) :
    Submodule z.G.CC (Fin M.FreeModuleRank₂ → PowerSeries z.G.CC) :=
  Submodule.span z.G.CC {w | w ∈ z.K x ∧ ∀ ψ, Ψ ψ → (fun r => val z.β ψ (w r)) ∈ z.Cv ψ}

section
variable (hCL : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)
include hCL

theorem tr_K_hol_atEveryPrime {x : z.G.CC} {w} (hw : w ∈ z.K x) (r : Fin M.FreeModuleRank₂) : Hol z.β (w r) :=
  ((((hCL X M z).2.2.2.2.2.2.1 x).2.1 w).1 hw).1.1 r

theorem tr_J_mem_atEveryPrime {Ψ : AddChar M.B z.G.CC → Prop} (hΨ : ∀ ψ, Ψ ψ → Tors z.β ψ) (x : z.G.CC) (w) :
    w ∈ tr_J_atEveryPrime z Ψ x ↔ w ∈ z.K x ∧ ∀ ψ, Ψ ψ → (fun r => val z.β ψ (w r)) ∈ z.Cv ψ := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem w h => exact h
  | zero =>
    refine ⟨zero_mem _, fun ψ h => ?_⟩
    have := (tr_V_atEveryPrime z hCL (hΨ ψ h)).C 0
    rw [map_zero] at this
    simp only [Pi.zero_apply, this]
    exact zero_mem _
  | add v w _ _ hv hw =>
    refine ⟨add_mem hv.1 hw.1, fun ψ h => ?_⟩
    simp only [Pi.add_apply, (tr_V_atEveryPrime z hCL (hΨ ψ h)).add (tr_K_hol_atEveryPrime hCL z hv.1 _) (tr_K_hol_atEveryPrime hCL z hw.1 _)]
    exact add_mem (hv.2 ψ h) (hw.2 ψ h)
  | smul a w _ hw =>
    refine ⟨Submodule.smul_mem _ _ hw.1, fun ψ h => ?_⟩
    simp only [Pi.smul_apply, PowerSeries.smul_eq_C_mul, (tr_V_atEveryPrime z hCL (hΨ ψ h)).mul ((tr_H_atEveryPrime z hCL).C _)
      (tr_K_hol_atEveryPrime hCL z hw.1 _), (tr_V_atEveryPrime z hCL (hΨ ψ h)).C]
    exact Submodule.smul_mem _ a (hw.2 ψ h)

theorem J_inf_cusps_eq_atEveryPrime (hCu : CuspStatementAtEveryPrime p) {Ψ : AddChar M.B z.G.CC → Prop} (hΨ : ∀ ψ, Ψ ψ → Tors z.β ψ) (x : z.G.CC) :
    tr_J_atEveryPrime z Ψ x ⊓ z.C.restrictScalars z.G.CC = z.CuspSections₂ x :=
  le_antisymm (fun w h => ⟨((tr_J_mem_atEveryPrime hCL z hΨ x w).1 h.1).1, h.2⟩) fun w h =>
    ⟨Submodule.subset_span ⟨h.1, fun ψ hψ => (tr_pt_atEveryPrime z hCL hCu).2.2.2 ψ (hΨ ψ hψ) w h.2 (tr_K_hol_atEveryPrime hCL z h.1)⟩, h.2⟩

theorem kerY_eq_J_one_atEveryPrime (x : z.G.CC) : z.CuspValuedAtZeroSections x = tr_J_atEveryPrime z (· = 1) x := by
  refine congrArg _ (Set.ext fun w => and_congr_right fun hw => ?_)
  simp only [forall_eq, tr_val_one_atEveryPrime z hCL (tr_K_hol_atEveryPrime hCL z hw _)]

theorem tr_K_atEveryPrime (x : z.G.CC) : z.K x = tr_J_atEveryPrime z (fun _ => False) x := by
  ext w
  rw [tr_J_mem_atEveryPrime hCL z (fun _ h => h.elim)]
  simp

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
