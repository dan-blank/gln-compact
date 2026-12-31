import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.ElementaryDivisors
import GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Powers
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Lattices
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.PermutationInvariance
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Defs
import GaussianModel.RankTwo.SecondReduction.Eigenvalues.RankContraction
import GaussianModel.RankTwo.SecondReduction.Eigenvalues.LatticeRigidity
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Sections.Relations
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Limits.LatticeGeneration
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.SubspaceValue
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.CommutingProjections
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LoomisWhitney.GeneralSection
import GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.Field
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Main
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Homomorphisms
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower
import GaussianModel.Foundations.Laurent.Series.Scalars
import GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.LeadingTerms
import GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Basic

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {V : Hodge.Variety F} {B : Fibre V.const} {a : Letters F} {f g h : B.Arc → ℝ≥0∞} {I J : ℝ → B.κ.Sub Unit}
  {K : ℝ → ℝ → B.κ.Sub Unit} {ε d : ℝ}

variable (B a h K) in
structure Above : Prop where
  le : ∀ δ > 0, ∀ s, K δ s ≤ B.c (a.power V.const s).1.source
  above (w c) : .ofReal c < h w → Tendsto (fun p : ℝ × ℝ × B.Arc => p.2.2.cdf (a.power V.const p.2.1).1.source (a.power V.const p.2.1).1.kernel
    (K p.1 p.2.1) (p.2.1 * c)) (𝓝[>] 0 ×ˢ atTop ×ˢ w.near) (𝓝 0)

variable [Complete F] (fin : a.Finite V)
include fin

end SteinbergRankThree.Gauss.Fibre
