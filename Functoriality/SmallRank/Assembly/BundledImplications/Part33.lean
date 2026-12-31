import Functoriality.SmallRank.Assembly.BundledImplications.Part02
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.liftGS : LiftG := ((BundledImplications.E.P1.liftImplication hGA1.p1) ((BundledImplications.E.P1.liftingInputs hGA1.p1 hCRe) s))
end AutomorphyLifting
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : SpectralCrystallineHypotheses)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.E.sys1 : SystemSmallAuxiliaryLevel := systemSmallAuxiliaryLevel_of_attachedProperties ((BundledImplications.E.P1.unitaryDatumImplication hGA1.p1) s) ((BundledImplications.E.P1.automorphyImplication₂ hGA1.p1) s) taylorWilesSystemExistsEveryRank_holds T.out0_holds ((BundledImplications.E.P1.fourthAuxImplication hGA1.p1 hCRe) s) _root_.TameTaylorWilesSystems.finIdx at' global_property_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.E.first_lifting_theorem_of_spectral : MinimalLiftingEveryRank := minimalLiftingEveryRank_of_attachedProperties RankTwoModularityLifting.LI.patchMain ((BundledImplications.E.LF.E.sys1 hGA1 hCRe) s) (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) (AutomorphyLifting.T.smoothUnramifiedPoint_of_tameGalois _root_.TameTaylorWilesSystems.tameGal)
  PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimLe at' exponent_finite_place_holds
end AutomorphyLifting.E
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : SpectralCrystallineHypotheses)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.E.hsGS : T.HsG := T.hsG ((BundledImplications.E.LF.E.first_lifting_theorem_of_spectral hGA1 hCRe) s)
  (T.crystallineExpectedWeightsEveryRank_of_attached ((BundledImplications.E.LF.E.first_lifting_theorem_of_spectral hGA1 hCRe) s) fiG inG AutomorphyLifting.T.adT bf ((BundledImplications.E.P1.galoisImplication hGA1.p1) s) at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds PolarisedDeformation.K.sim PolarisedDeformation.H.imUp fieldConstructions_unconditional)
  (T.harrisInducedPairEveryRank_of_inducedUnramified fieldConstructions_unconditional PolarisedDeformation.K.sim fiG AutomorphyLifting.T.adT PolarisedDeformation.H.imUp) inG ((BundledImplications.E.P1.everyRankLiftingClause hGA1.p1) lifting_first_hypotheses_hold ((BundledImplications.E.P1.galoisImplication hGA1.p1) s) at') bf ((BundledImplications.E.P1.galoisImplication hGA1.p1) s) at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.E.liftGS : LiftG :=
  liftG_of_attachedPropertiesHalfExponent ((BundledImplications.E.P1.fifthAuxImplication hGA1.p1) s) ((BundledImplications.E.LF.E.hsGS hGA1 hCRe) s) ((BundledImplications.E.P1.towerDescentImplication hGA1.p1) s) (BundledImplications.E.P1.potentiallyIwahoriImplication hGA1.p1) bf tw at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
end AutomorphyLifting.E
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.E.automorphy_lifting_step_cm : AutomorphyLiftingStepCM := automorphyLiftingStepCM_of ((BundledImplications.E.LF.E.liftGS hGA1 hCRe) ((BundledImplications.E.P1.liftingInputsEveryRank hGA1.p1 hCRe) s)) ((BundledImplications.E.LF.liftGS hGA1 hCRe) s) (BundledImplications.E.P1.ascentImplication hGA1.p1) ((BundledImplications.E.P1.descentImplication₂ hGA1.p1 hCRe) s) at'
end AutomorphyLifting.E
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.egU : DisjointCMDescent := disjointCMDescentImplication_holds ⟨(BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).core.gl, (BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).op4.op3.supercuspidalCorrespondenceExists_holds⟩ ((BundledImplications.E.P1.fromLifting_galois hGA1.p1 hCRe) s) (BundledImplications.E.P1.fromLifting_auxImplication hGA1.p1) cuspidalityParallelWeight_holds (BundledImplications.E.P2.fromLifting_thirdAuxImplication hGA1.p2) (BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).bcW
  (BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).op4.op3.op2.tensorSymmetricClause_cmField (CyclicBaseChange.bcF (BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).core.gl) (BundledImplications.E.P2.fontaineMazur_auxImplication hGA1.p2) cc
include hGA1 hCoh hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.solU : SolubleDescentParallelWeight := (BundledImplications.E.P1.fromLifting_solvableOf hGA1.p1 hCoh) ((BundledImplications.E.P1.fromLifting_galois hGA1.p1 hCRe) s) (BundledImplications.E.P2.fromLifting_thirdAuxImplication hGA1.p2) (BundledImplications.E.P1.f_SO_M_ac hGA1.p1) (BundledImplications.K.main_theorem_of_hypothesis hGA1.toA2) (CyclicBaseChange.bcF (BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).core.gl) trEq' (BundledImplications.E.P2.fontaineMazur_auxImplication hGA1.p2)
include hGA1 hCoh hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.fontaineMazurOddWeight_of_residualAutomorphy (k : LgK) (C : ℕ) (Q : ResidualMatrixCondition) (h : 6 ≤ C) (r : ResidualPotentialAutomorphy C Q) : FontaineMazurOddWeight C Q :=
  fontaineMazur_oddWeight_implication ((BundledImplications.E.LF.E.automorphy_lifting_step_cm hGA1 hCRe) s) k ((BundledImplications.E.FontaineMazurFromLifting.G.egU hGA1 hCRe) s) ((BundledImplications.E.FontaineMazurFromLifting.G.solU hGA1 hCoh hCRe) s) C Q h r
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCoh hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.fontaineMazurOddWeight_of_residualPotentialAutomorphy (C : ℕ) (Q : ResidualMatrixCondition) (h : 6 ≤ C) (r : ResidualPotentialAutomorphy C Q) : FontaineMazurOddWeight C Q := (BundledImplications.E.FontaineMazurFromLifting.G.fontaineMazurOddWeight_of_residualAutomorphy hGA1 hCoh hCRe) s lgK C Q h r
include hGA1 hCoh hSBg hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.fmS : FontaineMazurStatements.FontaineMazurParallelWeight := fontaineMazur_of_oddWeight ((BundledImplications.E.FontaineMazurFromLifting.G.fontaineMazurOddWeight_of_residualPotentialAutomorphy hGA1 hCoh hCRe) s 6 entriesInPrimeField le_rfl (BundledImplications.E.P2.residualPotentialAutomorphy₃ hGA1.p2 hCoh hSBg)) lgK RamanujanSelberg.up
include hGA1 hCoh hSBg hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.sysS : FontaineMazurStatements.CompatibleSystemModularityParallel := sysOf ((BundledImplications.E.FontaineMazurFromLifting.G.fmS hGA1 hCoh hSBg hCRe) s) bigImageParallelWeight_holds
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.sys : FontaineMazurStatements.CompatibleSystemModularityParallel := (BundledImplications.E.FontaineMazurFromLifting.G.sysS hGA1 hCoh hSBg hCRe) (FurtherClosedImplications.ModularityImplications.G.spec htwistedSpectral)
end TotallyRealModularity.G
end
