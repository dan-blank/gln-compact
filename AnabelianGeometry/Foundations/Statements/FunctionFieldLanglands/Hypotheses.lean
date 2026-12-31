import AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
import AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import AnabelianGeometry.Foundations.Statements.ProductFormula.Part04
import AnabelianGeometry.Foundations.Statements.BaseChange.Closure
import AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.EigenvalueFamilies
import AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.RamifiedWittVectors
import AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.EigenformOrthogonality
import AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.CharacterPowers
namespace PadicSections.G.FunctionFieldLanglands
open B2 Cv
def ExponentialSumFacts : Prop := E1 ∧ E3 ∧ E4 ∧ E5 ∧ Rec ∧ NewtonPowerSumsBoundRoots ∧ Gram ∧ Rts ∧ Cls4 ∧ LocalSystemEquidistribution.Lan
def CurveSystemFacts : Prop := HCh ∧ HAv ∧ MergeForAll ∧ ConjugateInductionRestriction ∧ SumOfTwistedInductions ∧ SimpleSystemTraceIndependence ∧ OrthogonalityOnCurve ∧ WeakChebotarevFunctionField ∧ LocalSystemEquidistribution.Lin ∧ LocalSystemEquidistribution.CurveAsChartDictionary
def CuspFormHypothesesConjunction : Prop := DoubleCosetMass.M0 ∧ DoubleCosetMass.MassUnfolding ∧ DoubleCosetMass.MassLevelChange ∧ DoubleCosetMass.MassHeckeAdjoint ∧ G0 ∧ G1 ∧ B0 ∧ C0 ∧ B2.RiemannRochForAdelicFamily ∧ CuspFormDualInvolution ∧ CuspFormsFiniteSupport ∧ Four ∧ WhittakerFunctionUniqueness₂ ∧ UnipotentQuotientVolume ∧ PoincareSeriesUnfolding ∧ LocalZetaHeckeIdentity ∧ ShintaniFormulaPlacewise ∧ FormDeterminedByMirabolicWhittaker ∧ FiniteCuspDataOfLevel ∧ CuspFormTwistsAndAdjoints ∧ CuspFormOrthogonalUnlessDual ∧ HeckeEigensystemProperty ∧ ScL ∧ Irr ∧ Irr1 ∧ HoweMeanOnPartOfBadSet ∧ LevelOffBadSetForLocalGroups ∧ WhittakerChangeOfValues ∧
  EulerProductLogDerivative₂ ∧ EulerProductRankinSelbergExpansion ∧ ThetaSeriesUnfolding ∧ ThetaSeriesTransformation ∧ R0 ∧ R3 ∧ RankinSelbergZerosPolesLocation ∧ RayCharacterTwistNoSelfTwist ∧ Diag ∧ Howe ∧ ScC ∧ GodementJacquetPoisson
def LocalAlgebraFacts : Prop := Lo.IwasawaCartanDecomposition ∧ Lo.ZMu ∧ Lo.Pieri ∧ Lo.HoweSubgroupProperties ∧ Lo.IwL ∧ Lo.Chain ∧ Lo.LineStabilizerInvariantVanishing ∧ Lo.RationalMatrixFunctionalEquation ∧ Lo.NoPole ∧ SymmetricFunctionAlgebra.SchurFunctionExistsUnique ∧ SymmetricFunctionAlgebra.Cauchy
def CharacterFacts : Prop := ProductFormulaTraceTheory.Rec ∧ ProductFormulaTraceTheory.ArtinSchreierExistence ∧ ProductFormulaTraceTheory.HMu ∧ ProductFormulaTraceTheory.HFm
def InducedMatrixStatement : Prop := ∀ (G R : Type) [Group G] [CommRing R] (H : Subgroup G) [H.FiniteIndex] d (f : ProductFormulaTraceTheory.MatrixValuedFunction G R d), ProductFormulaTraceTheory.IsMultiplicativeOn₄ H f → ∃ U : G →* GL (Fin (H.index * d)) R,
  (∀ g, (∀ x, x⁻¹ * g * x ∈ H ∧ f (x⁻¹ * g * x) = 1) → U g = 1) ∧ ∀ g : (⊤ : Subgroup G), (U g).val.charpolyRev = ProductFormulaTraceTheory.ik H ⊤ (ProductFormulaTraceTheory.k1 f) g
def OmC : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : HR.Qb →+* PadicAlgCl l) (i : HR.Qb →+* ℂ), ∃ e : PadicAlgCl l ≃+* ℂ, ∀ x, e (j x) = i x
def FunctionalEquationFrameExists := All fun l _ ka K _ _ _ C _ S _ sq => ∀ (W : Sys C l S) (k : ℕ) (v : P ka K), W.c = 1 → W.d = k + 2 → (Set.range fun g => Matrix.GeneralLinearGroup.det (W.ρ g)).Finite →
  v.1 ∉ S → v.deg.Prime → W.d < v.deg → ∃ F : Cv.AdditiveCharacterFrame ka K (PadicAlgCl l), F.IsAdmissibleAdditiveCharacterFrame ∧ F.v = v ∧ F.sq = sq ∧ (∀ x, x ∈ F.S ↔ x.1 ∈ S) ∧ HasRankAndHeckeDeterminant F (k + 2) (W.sat ka) ∧ FunctionalEquationHypothesis₂ F (W.sat ka) k
def J4w : Prop := OmC → ExponentialSumFacts → CurveSystemFacts → VirtualProductForAll → RankinSelbergForAll → HOrth2 → CuspidalClosureForAll → CuspidalPointCountForAll → SpanForAll
def J4z : Prop := ExponentialSumFacts → CurveSystemFacts → ZeroConditionForAll
def J4m : Prop := OmC → ExponentialSumFacts → CurveSystemFacts → VirtualProductForAll → RankinSelbergForAll → HOrth2 → CuspidalClosureForAll → SupercuspidalPointCountForAll → SpanForAll → HMono
def J4s : Prop := ExponentialSumFacts → CurveSystemFacts → TestCharactersExist → BaseChangeForAll → CuspidalClosureForAll → HMono → GaloisSupercuspidalForAll false
def J4a : Prop := OmC → CurveSystemFacts → CuspFormHypothesesConjunction → LocalAlgebraFacts → CharacterFacts → RankinSelbergForAll → ProductFormulaForAll → HAllP
def J4t : Prop := HAllP → GaloisSupercuspidalForAll false → GaloisSupercuspidalForAll true
def J6a : Prop := CuspFormHypothesesConjunction → LocalAlgebraFacts → MultivariableSenOperator ∧ WhittakerSumInvariance ∧ ProPSurfaceGroupDuality ∧ W8 ∧ FiniteSpacesSmallRoots ∧ GodementJacquetCoefficient ∧ WhittakerUnfolding
def ConverseTheoremTwists : Prop := CuspFormHypothesesConjunction → LocalAlgebraFacts → WhittakerSumInvariance → W8 → FiniteSpacesSmallRoots → GodementJacquetCoefficient → WhittakerUnfolding → CoprimeFunctionalEquationStep
def J6c : Prop := CuspFormHypothesesConjunction → MultivariableSenOperator → WhittakerSumInvariance → ProPSurfaceGroupDuality → AbelRelationTateTwists
def J6e : Prop := OmC → CharacterFacts → CSup → FunctionalEquationFrameExists → CoprimeFunctionalEquationStep → AbelRelationTateTwists → ConverseTheoremForAll
def J9a : Prop := OmC → ExponentialSumFacts → CurveSystemFacts → HOrth2 → CuspidalClosureForAll → SpanForAll → ConverseTheoremForAll → HOne
def J9c : Prop := OmC → ExponentialSumFacts → CurveSystemFacts → LocalSystemEquidistribution.RealC → RankinSelbergForAll → HOrth2 → CuspidalClosureForAll → SpanForAll → HOne → HAllP → LanglandsCorrespondenceForAll
def J7 : Prop := DworkTheory.D2 → DworkTheory.D3 → DworkTheory.D4 → HDw
def J8a : Prop := CurveSystemFacts → RationalPointSumClosure → IsotypicSumOnSquare → TestCharactersExist → HCof
def J8b : Prop := ExponentialSumFacts → CurveSystemFacts → HDw → Key → QuotientForAll
def J8c : Prop := ExponentialSumFacts → CurveSystemFacts → ProductFormulaTraceTheory.B1 → InducedMatrixStatement → DescentForAll
def J8d : Prop := ExponentialSumFacts → CurveSystemFacts → ProductFormulaTraceTheory.FieldOfCoverExists → InducedMatrixStatement → CharpolyFactorPow → HCof → QuotientForAll → DescentForAll → URv
end PadicSections.G.FunctionFieldLanglands
