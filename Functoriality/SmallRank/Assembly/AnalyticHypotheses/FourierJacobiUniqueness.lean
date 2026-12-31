import Functoriality.SmallRank.Statements.SymplecticTransfer.LocalHypotheses
import Functoriality.SmallRank.PadicGroups.SymplecticModels.CompactOpenIndices
import Functoriality.SmallRank.PadicGroups.SymplecticModels.MirabolicDescent
import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.CoverTopology
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.Topology
import Functoriality.SmallRank.PadicGroups.Decompositions.IwasawaIntegration
import Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.KirillovModel
import Functoriality.SmallRank.PadicGroups.SmoothRepresentations.CompactCoefficientsCuspidal
import Functoriality.SmallRank.RealGroups.Symplectic.WhittakerFunctions
import Functoriality.SmallRank.PadicGroups.Decompositions.GindikinKarpelevichPositivity
import Functoriality.SmallRank.RepresentationTheory.SchurFunctions.DualityAndBounds
import Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.PeterWeyl
import Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurOrthogonality
import Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.PrincipalSeries
import Functoriality.SmallRank.RealGroups.Symplectic.HarishChandraXi
import Functoriality.SmallRank.RepresentationTheory.SchurFunctions.HoweDuality
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.ConstantTerms
import Functoriality.SmallRank.Adeles.ReductionTheory.SymplecticFiniteVolume
import Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.GeneralLinear
import Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.AbstractFlath
import Functoriality.SmallRank.RepresentationTheory.Admissibility.Main
import Functoriality.SmallRank.RepresentationTheory.Admissibility.IntegrableIdempotents
import Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Functoriality.SmallRank.HarmonicAnalysis.HarishChandraXi.HaarMeasures
import Functoriality.SmallRank.PadicGroups.GelfandKazhdan.Main
import Functoriality.SmallRank.AutomorphicForms.FourierExpansion.SatakeBound
import Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.WhittakerFunctional
import Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.Main
import Functoriality.SmallRank.PadicGroups.BernsteinBlocks.InducedSubquotients
import Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.Main
import Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
section
open NumberField IsDedekindDomain
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n) (C : SemilocalMetaplecticCovers ψ n)
  (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ)
structure FunctorialLiftHypotheses : Prop where
  ck : GenericExponentBound ψ m σ0
  auxiliaryFact : CasselmanShalikaSp ψ m σ0 ℒ
  lbasic : LBasic ψ m σ0 ℒ
  gam : InGamMul ψ m σ0 ℒ
  rs : RankinSelbergFunctionalEquation ψ m σ0 ℒ l
variable {ψ m σ0 ℒ M C l ε}
end LocalHarmonicAnalysis
end
end
