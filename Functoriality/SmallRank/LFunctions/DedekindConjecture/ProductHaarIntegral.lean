import Functoriality.SmallRank.TraceFormula.SpectralSeparation.ProductTestFunctions
import Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI PsiE UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals Triv CuspFn AutomorphicKernel cv adj)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix IsRationalFundamentalDomain PartialWhittakerCoefficient χb cb pW Adm AdmΦ IsSec EqualRankIntegral₂ IsLocalFactorData LfK pureTensor₃ lr ad adI)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.van
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def In (Ψ : AdelicRowVector K (Fin n) → ℂ) (x y : G K n → ℂ) (s : ℂ) (g : G K n) : ℂ := x g * y g * (Ψ (lr g) * (ad g : ℂ) ^ s)
variable {μ : Measure (G K n)} {DP : Set (G K n)} {Ψ : AdelicRowVector K (Fin n) → ℂ}
def Q (μ : Measure (G K n)) (DP : Set (G K n)) (Ψ : AdelicRowVector K (Fin n) → ℂ) (x y : G K n → ℂ) : Prop :=
  (∀ s : ℂ, 1 < s.re → IntegrableOn (In Ψ x y s) DP μ) ∧ ∃ E, IsZetaDivisibleInStrip E ∧ Cont E (EqualRankIntegral₂ μ DP x y Ψ)
end DedekindConjecture.van
end
end
