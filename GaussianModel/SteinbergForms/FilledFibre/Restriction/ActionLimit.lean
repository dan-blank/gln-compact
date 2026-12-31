import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.FreeRing
import GaussianModel.SteinbergForms.Leaf.Period.BoundedPoints
import GaussianModel.SteinbergRankThree.Adic.BoundedOperators
import GaussianModel.SteinbergRankThree.Labels.CutAxioms
import GaussianModel.Ramanujan.Labels.Defs
import GaussianModel.SteinbergRankThree.Adic.OperatorCalculus
import GaussianModel.SteinbergRankThree.Adic.Lattice.Defs
import GaussianModel.SteinbergRankThree.Adic.Lattice.Sites
import GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.AlmostIdentityOperators
import GaussianModel.SteinbergForms.FilledFibre.Defs
import GaussianModel.SteinbergForms.Leaf.Period.MooreDeterminant
import GaussianModel.SteinbergForms.FilledFibre.FractionOperators.OperatorProducts
import GaussianModel.SteinbergForms.Leaf.Periods
import GaussianModel.MaassForms.RichFields.Stack
import GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces
import GaussianModel.Ramanujan.Variety.Constructions
import GaussianModel.SteinbergForms.FilledFibre.FractionOperators.BlockLinearAlgebra
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ProjectorEmbedding
import GaussianModel.SteinbergForms.FilledFibre.Forms.GaussVertex
import GaussianModel.Ramanujan.LengthCategory.Basic
import GaussianModel.SteinbergForms.FilledFibre.Forms.MatrixAsOperator
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Points
import GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import GaussianModel.RankTwo.Foundations.Weights.Constructions
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.FrameLimits
import GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers
import GaussianModel.SteinbergForms.FilledFibre.Restriction.MatrixCopies

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise NNReal MatrixGroups
variable {m : ℕ} [m.AtLeastTwo]

instance instAtLeastTwoHAddNatOfNat : (m + 1).AtLeastTwo := ⟨Nat.AtLeastTwo.prop.step⟩

end SteinbergForms.Filling.Stokes
