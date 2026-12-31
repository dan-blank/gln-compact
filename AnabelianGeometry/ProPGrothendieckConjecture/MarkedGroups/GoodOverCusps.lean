import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Main
import ForMathlib.Compatibility.MemLp

open AbsoluteGrothendieck

namespace ProPGrothendieck.D.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good Ctx Arith IsMod Mod Pt Step Sym Tr
noncomputable section
variable (p : ℕ) [Fact p.Prime]

export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 (Rad Good)

def IsFreeMarkedGroup (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) {g n : ℕ} (α β : Fin g → F) (x : Fin n → F) : Prop :=
  (p ≠ 2 ∧ IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ ProP p F ∧ IsFreeProP p (⊤ : Subgroup F) ∧ isJointlyContinuousAction p H0 F ρ ∧ 2 ≤ g) ∧
    (∀ (V : Subgroup F) (R : ℕ) (b : Fin R → V), IsOpen (V : Set F) → IsFreeProPBasis p V R b → 2 ≤ R) ∧ α = β ∧ Rad x = ⊥

structure Ctx where
  H0 : Subgroup (padicInertiaSubgroup p)
  F : Type
  [iG : Group F]
  [iT : TopologicalSpace F]
  [iTG : IsTopologicalGroup F]
  [iC : CompactSpace F]
  [iH : T2Space F]
  [iD : TotallyDisconnectedSpace F]
  ρ : H0 →* MulAut F
  g : ℕ
  n : ℕ
  α : Fin g → F
  β : Fin g → F
  x : Fin n → F
  hyp : IsFreeMarkedGroup p H0 F ρ α β x
  good : Good p ρ (Rad x)

attribute [instance] Ctx.iG Ctx.iT Ctx.iTG Ctx.iC Ctx.iH Ctx.iD

variable {p}

def IsMod (X : Ctx p) (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (ab : X.F → Fin (d + 1 + e) → ℤ_[p])
    (D : X.F → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) : Prop :=
  IsOpen (V : Set X.F) ∧ IsFreeProPBasis p V R b ∧
  ∃ (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    Pair p X.ρ V act ab ∧ IsFoxDerivationMatrix (R := R) (m := 0) p X.ρ V V act ab b Fin.elim0 D U ∧ Bare p d e R act c up U T

structure Mod (X : Ctx p) where
  V : Subgroup X.F
  d : ℕ
  e : ℕ
  R : ℕ
  b : Fin R → V
  ab : X.F → Fin (d + 1 + e) → ℤ_[p]
  D : X.F → Fin R → padicIntMvPowerSeries p (d + 1 + e)
  T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))
  ex : IsMod X V d e R b ab D T
  cap : Rad X.x ≤ V ∧ ∀ y ∈ Rad X.x, ab y = 0

namespace Mod
variable {X : Ctx p} (M : Mod X)
abbrev h : ℕ := M.d + 1 + M.e
abbrev B : Type := Fin M.h → ℤ_[p]
def FormHasWeight₃ (k : ℤ) (c : Fin M.h → ℂ_[p]) : Prop := (fun v : M.V => form c (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V k
end Mod

structure Pt {X : Ctx p} (M : Mod X) where
  c : Fin (M.d + 1) → Fin M.h → ℂ_[p]
  c_wt : ∀ j, M.FormHasWeight₃ 1 (c j)
  c_ind : LinearIndependent ℂ_[p] c
  G : GaussField₂ p (M.d + 1)

namespace Pt
variable {X : Ctx p} {M : Mod X} (z : Pt M)
def β (a : M.B) : z.G.CC := ∑ j, z.G.θ j * z.G.io (form (z.c j) a)
def T : Matrix (Fin M.R) (Fin M.R) (PowerSeries z.G.CC) := M.T.map (onS z.G.io z.β)
def K (x : z.G.CC) : Submodule z.G.CC (Fin M.R → PowerSeries z.G.CC) := KK z.β z.T (fun r => M.ab (M.b r)) x
def m (x : z.G.CC) : ℕ := Module.finrank z.G.CC (z.K x)
def P (x : z.G.CC) : z.G.De → M.B := z.G.PP z.β x
def eta (x : z.G.CC) : Fin M.h → Fin (M.d + 1) → z.G.CC := z.G.hy (z.P x)
def E (x : z.G.CC) (j k : Fin (M.d + 1)) : z.G.CC := z.G.frm (z.c j) fun i => z.eta x i k
end Pt
end
end ProPGrothendieck.D.L0


namespace ProPGrothendieck.D.L0
export _root_.AbsoluteGrothendieck.L0 (BaseChangeStatement Bare BaseStatement FreeModuleSplittingOnSigma SplittingOnTorsionTranslates Conv Eig EigBasis EmbeddingStatement Eqv EtaBoundByIndex FunAuxiliaryStatement)
export _root_.AbsoluteGrothendieck.L0 (GaussField₂ Hol IsHolomorphicOverRadius EtaEmbeddingNaturality EtaExistsUnique IndependenceStatement IsEig ThetaEigenvalueOnJets KK LeafExists RestrictionToSigmaRingHom Rat)
export _root_.AbsoluteGrothendieck.L0 (Rep TwistedActionsDiscIdentity SecAuxiliaryStatement Spec SplittingProperty Split ThetaConnection Tors ClassesEqOnTorsionTranslates OldEtaComponentsExtensionBound beta polynomialInSecondVariables)
export _root_.AbsoluteGrothendieck.L0 (chi dZ dd eps es expSeries_add₅ expSeries_zero₅ form groupInversionSubst linProd onS onZ)
export _root_.AbsoluteGrothendieck.L0 (shift toV val)
end ProPGrothendieck.D.L0
namespace ProPGrothendieck.D.L0.GF
export _root_.AbsoluteGrothendieck.L0.GaussField₂ (C' C'_alg CC De HoldsOnOpenGaussSubgroup FF FF_eq IsContinuousHomOnOpenSubgroup IsEtaFormOf IsIsometricAutomorphismOver PP dense)
export _root_.AbsoluteGrothendieck.L0.GaussField₂ (ext frm gauss hy io io_norm memIffMemRangeEmbedding kum mk norm_p rt zp)
export _root_.AbsoluteGrothendieck.L0.GaussField₂ (zp_cont θ κ)
end ProPGrothendieck.D.L0.GF
namespace ProPGrothendieck.D.W71
export _root_.AbsoluteGrothendieck.W71 (Act_Cut ArithmeticFormsExistDense EquivariantMapCommutesTheta EulerEigenvalueOnFunctionJets HiggsComponentsHolomorphic ThetaEigenvaluePureWeightOnSigma restrictionEquivariance_holds denseArithmeticFormsExist_holds leafBaseOverGaussField_holds₂ freeModuleSplittingOnSigma_holds w71_Cont equivariantMapCommutesWithTheta_holds)
export _root_.AbsoluteGrothendieck.W71 (gaussFieldIsometricEmbeddings_holds₂ functionJetsEigenvalue_holds etaBoundByIndex_holds discFunctionProperties_holds₃ higgsComponentsHolomorphic_holds etaExistsUnique_holds₂ etaEmbeddingNaturality_holds functionsDirectSumDecomposition_holds thetaEigenvalueOnJets_holds pureWeightJetsOnSigma_holds leafExists_holds₂ restrictionToSigmaRingHom_holds)
export _root_.AbsoluteGrothendieck.W71 (splittingProperty_holds)
end ProPGrothendieck.D.W71
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasTwo
export _root_.AbsoluteGrothendieck.W71.GaussFieldBase (base_all)
end ProPGrothendieck.D.W71.MarkedGroupLemmasTwo
namespace ProPGrothendieck.D.W71.Ch
export _root_.AbsoluteGrothendieck.W71.Ch (rescaleMapHom semilinearMap_es holomorphicClosureProperties maximalIdealPowSmallOnSigma hasHiggsComponents HS_eqv HS_lin hasHiggsComponents_of_coeff HS_uniq cyclotomicNearOneSubgroup isOpen_cyclotomicNearOneSubgroup beta_PP_eq_sub)
export _root_.AbsoluteGrothendieck.W71.Ch (PP_mul_eq_add thetaOperator_smul₂ classStabilizer₂ map_substAction_eq_inertiaAction_map smul_chi_eq_chi chi_map_mul norm_chi_eq_one chi_map_one finrank_kernel_eq_card_filter_eqv dZ_foxDerivative_eq_th_sub_one dd_series_smul pow_dvd_apply_of_norm_le)
export _root_.AbsoluteGrothendieck.W71.Ch (exponentEqv_refl exponentEqv_symm exponentEqv_trans eigensection_constantCoeff_es eigensection_derivative_es euler_sum_beta_single_mul_hy_eq_zero gaussField_eventually_forall_finset gaussField_eventually_and gaussField_eventually_mono eventually_norm_map_sub_lt form_eq_sum_form_single norm_le_norm_sum_gaussVariable_mul)
export _root_.AbsoluteGrothendieck.W71.Ch (gHom_PP_of_stabiliser higgsComponentsHolomorphic_of_eta hom_comp_fixingAutInclusion eq_of_beta_eq pointMap_io_mem_FF rankOneBaseCp_iota_eq_zc fixingAutInclusion₂ isKummerData_ext baseField_le_of_genOver pointMap_padicInt_linear continuous_and_exists_norm_lower_bound mapSeriesCoeffs)
export _root_.AbsoluteGrothendieck.W71.Ch (fieldExtension_map_es mem_KK_iff_isEig_and_dd_eq_zero norm_map_sub_self_le_of_fixed norm_chi_mul_map_sub_lt adapted_basis_auxiliary_lemma onS_fix onZ_const open_D ov_one_of_mem_De ov_inv_of_ov finrank_eig_eq_finrank_kernel_add_ite exists_rep_toV_eq_act)
export _root_.AbsoluteGrothendieck.W71.Ch (exists_finset_eqv_representatives₂ exists_pos_eqv_of_norm_sub_lt₂ toV_inj eigensectionClass_trans theta_mem_baseField gaussField_theta_ne_zero₂)
end ProPGrothendieck.D.W71.Ch
namespace ProPGrothendieck.D.W71.Ch.MarkedGroupLemmasThree
export _root_.AbsoluteGrothendieck.W71.Ch.holomorphicClosureProperties (add mk neg zero)
end ProPGrothendieck.D.W71.Ch.MarkedGroupLemmasThree
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasFour
export _root_.AbsoluteGrothendieck.W71.Du (moduleFormMatrix dotProduct_formMatrix_mulVec_eq_bf eulerOperator_add₃ derivation_dotProduct eulerOperator_comm_invA eulerOperator_mul₃ derivationAddHom₂ actV_eq_map_mulVec powerSeriesAction_map_zc action_comm_inversion bf_eq_dotProduct_moduleFormMatrix isLocallyConstant_mk_maximalIdeal_pow)
export _root_.AbsoluteGrothendieck.W71.Du (derivation_defect_eq_dotProduct_mulVec koszul_form_equivariant_baseChange inversionRingHom inversionHom_apply_eq_invA inversion_map_zc integralInversionRingHom continuous_integralInversion integralInversion_involutive integralInversion_th horizontal_of_equivariant_form continuous_of_isLocallyConstant_mk_pow split_exact_identities_of_unimodular_ker)
export _root_.AbsoluteGrothendieck.W71.Du (baseChange_surjective_and_ker_eq_line ringHom_map_dotProduct_comp ringHom_comp_mulVec map_relG ringHom_comp_vecMul pres_of_markSys push_alg substAction_comm_integralInversion groupElementUnit mvPowerSeries_map_coefficients_injective)
end ProPGrothendieck.D.W71.MarkedGroupLemmasFour
namespace ProPGrothendieck.D.W71.GoodOverCuspsExamples
export _root_.AbsoluteGrothendieck.W71.Ex (exists_independent_homs_zmod isPGroup_multiplicative_zmod₄ rel_eq_one_of_prod_eq_one two_le_rank_of_independent_homs functionalCoords apply_toV_eq_form weight_form_coeff_relation senOperator_matrix_eq chi_eq_rankOneBaseCp_iota apply_eq_linearForm_single linearForm_equivariant_of_integral linearForm_toV_eq_form)
export _root_.AbsoluteGrothendieck.W71.Ex (coeffs_eq_zero_of_sum_forms_eq_zero eq_zero_of_linearForm_eq_zero restrictToOpenSubgroup isFoxDerivationMatrix_restrictToOpenSubgroup restrictToOpenSubgroup_gal restrictToOpenSubgroup_mem restrictToOpenSubgroup_pair linearForm_sum_smul form_mem_weight_one_of_equivariant)
end ProPGrothendieck.D.W71.GoodOverCuspsExamples
namespace ProPGrothendieck.D.W71.Fn
export _root_.AbsoluteGrothendieck.W71.Fn (fn_ind)
end ProPGrothendieck.D.W71.Fn
namespace ProPGrothendieck.D.W71.Fn.fn_Set
export _root_.AbsoluteGrothendieck.W71.Fn.fn_Set (hL hr hΞ hβ mk)
end ProPGrothendieck.D.W71.Fn.fn_Set
namespace ProPGrothendieck.D.W71.Gf
export _root_.AbsoluteGrothendieck.W71.GaussFieldEmbeddings (isCompatibleRootsOfUnity_eps nonempty_gaussField etaBoundByIndex_of_finite_extensions etaExistsUnique_holds)
end ProPGrothendieck.D.W71.Gf
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasSix
export _root_.AbsoluteGrothendieck.W71.GaussFamilies (exists_dense_arithmetic_forms gh_emb etaEmbeddingNaturality_of_etaExistsUnique)
end ProPGrothendieck.D.W71.MarkedGroupLemmasSix
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasSeven
export _root_.AbsoluteGrothendieck.W71.Js (pure_weight_jets_on_sigma_of_axFixedFields)
end ProPGrothendieck.D.W71.MarkedGroupLemmasSeven
namespace ProPGrothendieck.D.W71.GoodOverCuspsPoints
export _root_.AbsoluteGrothendieck.W71.Pn (restriction_to_sigma_equivariant isAlgebraicOverSubfield_trans_of_genOver coboundary_of_vanishes_on_finite_index_normal norm_io_chi_le_one io_chi_one exists_normal_finite_index_fixing_finset ringAut_fixes_of_genOver isAlgebraicOverSubfield_generator_of_genOver weight_one_cocycle_is_coboundary solution_io_mem_FF isOpen_setOf_pow_dvd₃ exists_open_nhds_subset_image_fixer)
export _root_.AbsoluteGrothendieck.W71.Pn (theta_apply_mem_gaussField_FF)
end ProPGrothendieck.D.W71.GoodOverCuspsPoints
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasEight
export _root_.AbsoluteGrothendieck.W71.Sn (equivariant_map_commutes_with_theta function_jets_eigenvalue_of_pure_weight restrictionToSigmaHom restrictionToSigmaHom_apply thetaEigenvalueOnJets_at_one restrictionToSigmaRingHom_of_jets)
end ProPGrothendieck.D.W71.MarkedGroupLemmasEight
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasTen
export _root_.AbsoluteGrothendieck.W71.Ti (freeModuleSplittingOnSigma_of_leafExists)
end ProPGrothendieck.D.W71.MarkedGroupLemmasTen
namespace ProPGrothendieck.D.W72
export _root_.AbsoluteGrothendieck.W72 (SplittingComparisonReduction DirectSumReduction GenerationReduction EigensectionIsoReduction MultiplicationMatrixReduction TorsionTranslationReduction Bd Cmp_Cut Cong Core_Cut Dir_Cut Gen_Cut)
export _root_.AbsoluteGrothendieck.W72 (IsSublatticeBasisIso Iso_Cut KernelEigensectionsVanishingAtTorsion KernelEigensectionsVanishingAtZero Lin Mult_Cut IsNearModLattice Rank_Cut Sys Tate Tau_Cut ev0)
export _root_.AbsoluteGrothendieck.W72 (splitting_comparison_near_points eigensection_iso_of_directSum)
end ProPGrothendieck.D.W72
namespace ProPGrothendieck.D.W72.Cmp
export _root_.AbsoluteGrothendieck.W72.SplittingComparison (cmp_main)
end ProPGrothendieck.D.W72.Cmp
namespace ProPGrothendieck.D.W72.Core
export _root_.AbsoluteGrothendieck.W72.Core (core_main rank_main)
end ProPGrothendieck.D.W72.Core
namespace ProPGrothendieck.D.W72.Eta
export _root_.AbsoluteGrothendieck.W72.Eta (gaussField_map_mem_subfield et_ev_and et_fix et_form_add et_form_le et_form_sub et_idx gaussField_constant_mem_subfield et_level norm_padicInt_embedding_eq et_θ_mem et_θ_norm)
end ProPGrothendieck.D.W72.Eta
namespace ProPGrothendieck.D.W72.Fox
export _root_.AbsoluteGrothendieck.W72.Fox (theta_intertwining_of_matrix linearMap_pi_eq_sum_single hol_mono_of_range_subset lin_comp_linearMap_eq_sum itw_refl_of_le crossedMap_eq_sum_of_basis onS_iota restriction_pushforward_eq foxMatrix_intertwines_padicComplex isHom_map_pow_eq_nsmul)
end ProPGrothendieck.D.W72.Fox
namespace ProPGrothendieck.D.W72.Iso
export _root_.AbsoluteGrothendieck.W72.Iso (dir_main iso_main)
end ProPGrothendieck.D.W72.Iso
namespace ProPGrothendieck.D.W72.Mult
export _root_.AbsoluteGrothendieck.W72.Mult (gen_main mult_main)
end ProPGrothendieck.D.W72.Mult
namespace ProPGrothendieck.D.W72.Sex.actionClosedPredicate
export _root_.AbsoluteGrothendieck.W72.Sex.actionClosedPredicate (P act add mk neg sub zero)
end ProPGrothendieck.D.W72.Sex.actionClosedPredicate
namespace ProPGrothendieck.D.W72.Step
export _root_.AbsoluteGrothendieck.W72.Step (st_card st_dim map_restriction_eq st_notin st_rank_map st_rk_ge st_rk_le st_sup)
end ProPGrothendieck.D.W72.Step
namespace ProPGrothendieck.D.W72.Tau
export _root_.AbsoluteGrothendieck.W72.TorsionTranslation (tau_main)
end ProPGrothendieck.D.W72.Tau
namespace ProPGrothendieck.D.W72.MarkedGroupLemmasEleven
export _root_.AbsoluteGrothendieck.W72.Th (th_J th_J_eq th_J_phi th_bas th_exp th_form_smul th_onto th_split_congr)
end ProPGrothendieck.D.W72.MarkedGroupLemmasEleven
namespace ProPGrothendieck.D.W72.U
export _root_.AbsoluteGrothendieck.W72.U (lin_comp_ringHom₂ lin_beta_comp_embedding lin_map_neg eigenvalue_count_torsionTranslate exists_gaussField_embedding_of_injection continuous_of_lin eventually_near_iff_eqv latticeCosetSetoid exists_perm_of_fibre_card_eq split_perm_twist_exp)
end ProPGrothendieck.D.W72.U
namespace ProPGrothendieck.D.ConstantClassPlane
export _root_.AbsoluteGrothendieck.ConstantClassPlane (IteratedPowerSeries ex g1 g2)
end ProPGrothendieck.D.ConstantClassPlane
namespace ProPGrothendieck.D.ConstantClassPlane.Latn.LaH
export _root_.AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice.NormedLatticeData (mk smul)
end ProPGrothendieck.D.ConstantClassPlane.Latn.LaH
namespace ProPGrothendieck.D.ConstantClassPlane.Line.multUltrametricNorm
export _root_.AbsoluteGrothendieck.ConstantClassPlane.Line.multUltrametricNorm (add mk mul one pos zero)
end ProPGrothendieck.D.ConstantClassPlane.Line.multUltrametricNorm
namespace ProPGrothendieck.D.ConstantClassPlane.MarkedGroupLemmasTwelve
export _root_.AbsoluteGrothendieck.ConstantClassPlane.PB (A De F K Norm a2 act ga hFun iA io io_norm)
export _root_.AbsoluteGrothendieck.ConstantClassPlane.PB (mk norm_p r Γ β γ ρ χ)
end ProPGrothendieck.D.ConstantClassPlane.MarkedGroupLemmasTwelve
namespace ProPGrothendieck.D.ConstantClassPlane.MarkedGroupLemmasThirteen
export _root_.AbsoluteGrothendieck.ConstantClassPlane.PlaneClassData (D1 KernelZeroConstantTerm T U d jets m mk w0 x δ κ)
end ProPGrothendieck.D.ConstantClassPlane.MarkedGroupLemmasThirteen
namespace ProPGrothendieck.D.TransportRankOne
export _root_.AbsoluteGrothendieck.TransportRankOne (CoefficientwiseDerivation₂ GenericOrGeneratorStatement EigenvalueShiftOperators ConvergesOnOpenPolydisc₂ EigensectionsInKernelDelta HasGrowthOrderLeOne TorsionTranslationRingHom IsPrimePowerTorsionPoint evZ iA latticeMapMatrix₂ res)
export _root_.AbsoluteGrothendieck.TransportRankOne (torsionTranslationRingHom_main)
end ProPGrothendieck.D.TransportRankOne
namespace ProPGrothendieck.D.TransportRankOne.Cof.MarkedGroupLemmasFourteen
export _root_.AbsoluteGrothendieck.TransportRankOne.Cof.cf_H (ext ext_iff mk x y z)
end ProPGrothendieck.D.TransportRankOne.Cof.MarkedGroupLemmasFourteen
namespace ProPGrothendieck.D.TransportRankOne.Res
export _root_.AbsoluteGrothendieck.TransportRankOne.Res (torsionTranslationRingHom_holds)
end ProPGrothendieck.D.TransportRankOne.Res
namespace ProPGrothendieck.D.TransportRankOne.S0
export _root_.AbsoluteGrothendieck.TransportRankOne.S0 (gaussField_le_of_genOver gaussField_io_mem sz_j sz_theta_mem)
end ProPGrothendieck.D.TransportRankOne.S0
namespace ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen
export _root_.AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace (eigensection_SG1)
end ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen
namespace ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen.MarkedGroupLemmasSixteen
export _root_.AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace.holomorphicClosureProperties₂ (C X add es mk mono mul)
end ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen.MarkedGroupLemmasSixteen
namespace ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen.MarkedGroupLemmasSeventeen
export _root_.AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace.torsionValueProperties (C X add mk mul)
end ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen.MarkedGroupLemmasSeventeen
namespace ProPGrothendieck.D.TransportRankOne.Te
export _root_.AbsoluteGrothendieck.TransportRankOne.Te (fixes_subfield_of_fixes_generator)
end ProPGrothendieck.D.TransportRankOne.Te
namespace ProPGrothendieck.D.TransportRankOne.Tra
export _root_.AbsoluteGrothendieck.TransportRankOne.Tra (mapRescaleRingHom rescaleMap_es rescaleMap_subst isCj_kappa ab_conj_eq_of_isHom fin_castAdd_zero_eq₂ dZ_add_smul₂ dZ_single_one dZ_sum_smul rank_comparison_final_step galoisData_comp_inertiaConj isLocallyConstant_toZModPow_of_isHom₂)
export _root_.AbsoluteGrothendieck.TransportRankOne.Tra (hasSubst_es_sub_one₂ iA_eq_mvPowerSeries_map rankOneBaseCp_iota_eq₂ continuous_padicInt_linearEquiv omv_eq_sum_smul_col onS_pshC onS_th_sub_one psh_eq psh_lc psh_single psh_th rowCombinationLinearMap)
export _root_.AbsoluteGrothendieck.TransportRankOne.Tra (vM_qM_padicInt_cast eq_sum_smul_pi_single inertiaConjEquiv κ_coe isOpen_image_inertiaConjEquiv isOpen_preimage_inertiaConjEquiv)
end ProPGrothendieck.D.TransportRankOne.Tra
namespace ProPGrothendieck.D.PointsSpecialisationsForms
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms (CuspClassDecomposition ChowFormExistence IsGenericHyperplaneSection DerivationAgreementNormBound DerivationBoundAlgebraicExt AbelRelationFormalPart IsEulerPrimitiveFamily HolomorphicTorsionValues GenusZeroWeightNorm ImplicitDifferentialTrdegOne GaussFieldCocycleHypotheses IsChowForm)
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms (LinearProductSpecializes CurveSpecialisationProperties Shape SenTraceEqDetWeight auxiliaryForm chowFormExistence_holds derivationAgreementNormBound_holds implicitDifferentialTrdegOne₂ gaussFieldCocycleHypotheses_holds linearProductSpecializes_holds curveSpecialisationProperties_holds₂ senTraceEqDetWeight₂)
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms (etaComponentsExtensionBound_holds)
end ProPGrothendieck.D.PointsSpecialisationsForms
namespace ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasEighteen
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm (pointLinearForm chowFormExistence_of_specialisation curveSpecialisationProperties_holds)
end ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasEighteen
namespace ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasNineteen
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant (senTraceEqDetWeight_holds)
end ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasNineteen
namespace ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasTwenty
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant (derivationUniqueness_holds)
end ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasTwenty
namespace ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasTwentyOne
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.Dx (eqv_symm_of_linear eqv_trans_of_linear gaussField_ev_forall_fintype gaussField_ev_fixes_of_genOver)
end ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasTwentyOne
namespace ProPGrothendieck.D.PointsSpecialisationsForms.InG
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.GaussFieldCocycleHypotheses (ax1 d det eta ev ext gr h1c int kerDeriv kex kum)
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.GaussFieldCocycleHypotheses (ll mk nat pc pu res supp sw wc)
end ProPGrothendieck.D.PointsSpecialisationsForms.InG
namespace ProPGrothendieck.D.PointsSpecialisationsForms.Pl
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.Pl (gaussAut_apply_inv_apply implicitDifferentialTrdegOne_holds gaussAut_inv_apply_apply linearProductSpecializes_holds₂)
end ProPGrothendieck.D.PointsSpecialisationsForms.Pl
namespace ProPGrothendieck.D.PointsSpecialisationsForms.X2
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.X2 (x2_L0 norm_derivation_le_simple_extension x2_hom x2_root_ext x2_roots_pow)
end ProPGrothendieck.D.PointsSpecialisationsForms.X2
namespace ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasTwentyThree
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.Xr (simpleExtensionDerivationBound map_mem_FF_of_isometric kummerFieldDerivationBound singleFieldEtaBound natDegree_le_card_orbit gaussField_ev_comap relIndex_le_card_of_coset_injective exists_finset_orbit_card_le_relIndex norm_gaussField_theta)
end ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasTwentyThree
