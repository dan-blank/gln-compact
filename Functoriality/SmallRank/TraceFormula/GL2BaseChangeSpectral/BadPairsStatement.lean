import Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalFunctionalEquation
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb ψb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsAdelicUnipotentInvariant)
open DedekindConjecture (tf RightConvolution₄ IsHaarFundamentalDomainSetting)
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂)
section defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def lev {v : Pl K} (p : GLv (Fin n) v × GLv (Fin n) v) : ℝ := ‖p.1.val.det‖ * ‖p.2.val.det‖
def cc {v : Pl K} (C : UnitaryIdeleCharacterPair K) (p : GLv (Fin n) v × GLv (Fin n) v) : ℂ :=
  C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det p.1)) * C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det p.2))
end defs
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.LocalVanishingLemmas
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
instance t2v : T2Space (GLv (Fin n) v) := (SymplecticTransfer.gl_closedEmb (ι := Fin n) (A := Fv K v)).isEmbedding.t2Space
instance r1v : R1Space (GLv (Fin n) v) := T2Space.r1Space
end CyclicBaseChange.E.S.LocalVanishingLemmas
end
end
