import Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Functoriality.SmallRank.Assembly.ClosedImplications.Part28
import Functoriality.SmallRank.Assembly.ClosedImplications.Part29
import Functoriality.SmallRank.Assembly.ClosedImplications.Part31
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocalGlobalTorsion.Final
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.AttachedRepresentations.Final.core : T.Core := T.core_of T.coefficient_extension_holds T.sep_holds₂ T.splitting_statement_holds T.surjectiveOfResidualTraceNe_holds₂
  (T.galoisFamilyExists_of_ext_of_cft_of_galW T.coefficient_extension_holds T.cft_holds (FurtherClosedImplications.GaloisRepImplications.Top.galW hGA1 htwistedSpectral)) (T.admEx_of_chr T.chebotarev_degree_one_places_holds T.cft_holds (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) T.cft_holds
end LocalGlobalTorsion.Final
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
include hGA1 in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.lift1U (h2 : U.WeightZeroLiftingTheorem) : ModularityOverCMFields.Lift1U :=
  U.A.lift1M pglTwo_system_exists (FurtherClosedImplications.AuxiliaryImplications.a2i_holds hGA1) (FurtherClosedImplications.AuxiliaryImplications.a2o_holds hGA1) h2 (U.B.occurrenceTorsionToComplex_of_hypotheses U.a1f U.a1b B.complexProFree_holds B.cohomology_base_change) (U.B.eigensystem_of_pglTwoSystemExists U.a1b pglTwo_system_exists)
    (U.A.setup_exists G.discreteLog_character_exists) U.A.core
include hGA1 in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.lift0U (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (h2 : U.WeightZeroLiftingTheorem) : ModularityOverCMFields.Lift0U :=
  U.A.lift0M pglTwo_system_exists (FurtherClosedImplications.AuxiliaryImplications.a2i_holds hGA1) ho h2 (U.B.occurrenceTorsionToComplex_of_hypotheses U.a1f U.a1b B.complexProFree_holds B.cohomology_base_change) (U.B.eigensystem_of_pglTwoSystemExists U.a1b pglTwo_system_exists)
    (U.A.setup_exists G.discreteLog_character_exists) U.A.core
end DerivedPatching
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ArithmeticGroupCohomology
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.VH.siegelMiddleDegreeResidue_of_vanishing₂ (hV : MiddleDegreeVanishing.Van) (hB : TopBd) (hF : TopFin) (hH : Top.TopFinH) : SiegelMiddleDegreeResidue :=
  midU2_top BaseChangeAndInduction.Main.glob hV (FurtherClosedImplications.AuxiliaryImplications.chr_holds hGA1 htwistedSpectral) hB hF (LocallySymmetricDeRham.s6abs_of diesLift) (UniformisedCompactification.GroupCohomologyBaseChange.baseChU hH geoU UniformisedCompactification.UniversalCoefficientTorsion.universalCoefficientsDvr_holds levDesc)
end ArithmeticGroupCohomology
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ArithmeticGroupCohomology
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.VH.midU2_of_van (hV : MiddleDegreeVanishing.Van) : SiegelMiddleDegreeResidue := (FurtherClosedImplications.VH.siegelMiddleDegreeResidue_of_vanishing₂ hGA1 htwistedSpectral) hV topBd topFin Top.topFinH
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.VH.degreeShiftingUniform_of_vanishing (hV : MiddleDegreeVanishing.Van) : LocalGlobalTorsion.DegreeShiftingUniform :=
  degreeShifting_of_chebotarev_topFin (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) topFin (LocallySymmetricDeRham.pieceEx_of runEx2_holds ((FurtherClosedImplications.VH.midU2_of_van hGA1 htwistedSpectral) hV) localHeckeRingExists_holds lrgSplit residueMap_holds) psiEx2
end ArithmeticGroupCohomology
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.bcL' : L.BcL :=
  L.bcL (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.modularityLiftingOverBase_of_lift (b : Prop) (h : SplitLiftingStep b) : ModularityLiftingOverBase b := modularity_lifting_cm_reduction b h (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.tmp hGA1) L.quasiUnipotentInertia_holds L.fldL L.genOf (FurtherClosedImplications.PotentialModularityResults.U.bcL' hGA1) (Z.localParameterDetOne_of (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds) L.decomposedGenericPrimeAvoidsFinite_holds
  ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.potentialModularity_galoisCM hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)) ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.closed_statement_of_hypothesis hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)) imIrr
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.desc : DescentCompositeIrreducible := descent_of_sphericalBaseChangeExactCM ⟨(ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl, (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds⟩ (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds TotallyRealModularity.chebotarevDegreeOne_holds SolubleTowers.PrescribedCharacters.art
  ModularityAssembly.cusp (ClosedImplications.AutomorphicImplications.T.op hGA1).aiW (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.FirstModularityImplications.adj hGA1) (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl) TotallyRealModularity.trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)
  (Z.localParameterDetOne_of (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds) (Z.inertiaTrivialSphericalOrSteinberg_of (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1) Z.psU)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.cgK (h : CgAllD) : CgK := cgKOf h
  (bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)) L.fldL L.genOf L.decomposedGenericPrimeAvoidsFinite_holds
  (resOf imIrr) (Z.localParameterDetOne_of (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.potentialModularity_implication (b : Prop) (h : PotentialModularityCM b) : PotentialModularityGaloisDisjoint b :=
  potentialModularityImplication_of_hyp ⟨(ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl, (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds⟩ b h ModularityAssembly.cusp (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
end ModularityOverCMFields.U
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurCrystalline_of_lifts (b : Prop) (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : SplitLiftingStep b) (u : UnramifiedLiftingStep₂ b) (w : CgAllD) : FontaineMazurCrystalline₂ b :=
  fontaine_mazur_cm_reduction b ((FurtherClosedImplications.PotentialModularityResults.U.potentialModularity_implication hGA1) b (potential_modularity_reduction (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) TotallyRealModularity.chebotarevDegreeOne_holds b u curveC auxiliaryField_exists ((FurtherClosedImplications.PotentialModularityResults.modF hGA1 hCoh) h g) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.tmp hGA1) L.quasiUnipotentInertia_holds L.genOf (FurtherClosedImplications.PotentialModularityResults.U.bcL' hGA1) (Z.localParameterDetOne_of (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds)
    TotallyRealModularity.inertia_preserves_SL2_holds TotallyRealModularity.FontaineLaffaille.boxFl imIrr)) (FurtherClosedImplications.PotentialModularityResults.U.desc hGA1) ((FurtherClosedImplications.PotentialModularityResults.U.cgK hGA1) w) ((FurtherClosedImplications.PotentialModularityResults.U.modularityLiftingOverBase_of_lift hGA1) b s) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurCrystalline_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : Lift) (u : Lift0U) (w : CgAllD) : FontaineMazurCrystalline₂ False :=
  (FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurCrystalline_of_lifts hGA1 hCoh) False h g (liftOf.2.1 s) (liftOf.2.2.2 u) w
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.fontaineMazur_of_lifting_of_localGlobal (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : Lift) (u : Lift0U) (w : CgAllD) : FontaineMazurWithoutRamanujan := tru.2.1 ((FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurCrystalline_of_lifting hGA1 hCoh) h g s u w)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.modLift0 (s : Lift) : ModularityLiftingWithoutRamanujan := tru.2.2 ((FurtherClosedImplications.PotentialModularityResults.U.modularityLiftingOverBase_of_lift hGA1) False (liftOf.2.1 s))
end ModularityOverCMFields.U
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.fontaineMazur_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : Lift) (u : Lift0U) (w : CgAllD) : WithoutGenericity.FontaineMazurCrystallineCMSplit ∧ CrystallineAutomorphyCMField.Main ∧ OrdinaryModularityCMField.Main :=
  have f := (FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurCrystalline_of_lifting hGA1 hCoh) h g s u w
  ⟨(fontaine_mazur_transport RamanujanSelberg.up).1 f, crystallineAutomorphy_of_fontaineMazur ((fontaine_mazur_transport RamanujanSelberg.up).1 f), fontaineMazur_automorphy_cmField TotallyRealModularity.FontaineLaffaille.ordBox TotallyRealModularity.mdlEx TotallyRealModularity.lat RamanujanSelberg.tr f⟩
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurUnram_of_lifting (b : Prop) (h : ModularityLiftingOnePlaceBound) (g : LGp) (u : UnramifiedLiftingStep₂ b) (w : CgAllD) (x : FontaineLaffailleInertialCharsUnram) : FontaineMazurUnram b :=
  have S := (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds
  fontaine_mazur_unram_reduction b (potential_modularity_galois_unram_reduction ⟨(ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl, S⟩ b (potential_modularity_unram_reduction (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) TotallyRealModularity.chebotarevDegreeOne_holds b u curveV equalResidueDegreeFieldExists_holds ((FurtherClosedImplications.PotentialModularityResults.modF hGA1 hCoh) h g) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.tmp hGA1) L.quasiUnipotentInertia_holds L.genOf (FurtherClosedImplications.PotentialModularityResults.U.bcL' hGA1)
      (Z.localParameterDetOne_of S) TotallyRealModularity.inertia_preserves_SL2_holds x imIrr) ModularityAssembly.cusp (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1) TotallyRealModularity.inertia_preserves_SL2_holds imIrr) (FurtherClosedImplications.PotentialModularityResults.U.desc hGA1)
    (congruenceCMFieldUnramImplication_holds w (bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl S (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)) equalResidueDegreeFieldExists_holds L.genOf L.decomposedGenericPrimeAvoidsFinite_holds
      resU (Z.localParameterDetOne_of S) TotallyRealModularity.inertia_preserves_SL2_holds imIrr)
    (modularity_lifting_unram_reduction b u (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.tmp hGA1) L.quasiUnipotentInertia_holds equalResidueDegreeFieldExists_holds L.genOf (FurtherClosedImplications.PotentialModularityResults.U.bcL' hGA1) (Z.localParameterDetOne_of S) L.decomposedGenericPrimeAvoidsFinite_holds ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.potentialModularity_galoisCM hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)) ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.closed_statement_of_hypothesis hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)) imIrr) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurGL2CMUnramified_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (u : Lift0U) (w : CgAllD) (x : FontaineLaffailleInertialCharsUnram) : WithoutGenericity.FontaineMazurGL2CMUnramified :=
  (trV RamanujanSelberg.up).1 ((FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurUnram_of_lifting hGA1 hCoh) False h g (liftOf.2.2.2 u) w x)
end ModularityOverCMFields.U
end
