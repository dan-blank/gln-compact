import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.FreeRing
import GaussianModel.SteinbergForms.Leaf.Period.BoundedPoints
import GaussianModel.RankTwo.Foundations.ValuedFields.Fibre
import GaussianModel.RankTwo.Foundations.ValuedFields.Support
import GaussianModel.MaassForms.Reduction.Valuation.ResidueField
import GaussianModel.MaassForms.Reduction.ValuationRanks.PoleRanks
import GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import GaussianModel.MaassForms.RichFields.CountableSaturation
import GaussianModel.RankTwo.Foundations.ValuedLimits.ReducedTests
import GaussianModel.RankTwo.Foundations.ValuedLimits.TensorElementaryDivisors
import GaussianModel.MaassForms.AdicConstants.BoundedMatrices
import GaussianModel.SteinbergRankThree.Labels.CutAxioms
import GaussianModel.Ramanujan.Labels.Defs
import GaussianModel.SteinbergRankThree.Adic.OperatorCalculus
import GaussianModel.SteinbergRankThree.Adic.Lattice.ColumnModules
import GaussianModel.SteinbergRankThree.Labels.Jets
import GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import GaussianModel.RankTwo.Foundations.Weights.Basic
import GaussianModel.SteinbergForms.Leaf.Period.MooreDeterminant
import GaussianModel.MaassForms.RichFields.Hall.BidiagonalBlock
import GaussianModel.SteinbergForms.Leaf.Periods
import GaussianModel.MaassForms.RichFields.Stack
import GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces
import GaussianModel.Ramanujan.Variety.Constructions
import GaussianModel.Ramanujan.LengthCategory.Basic
import GaussianModel.MaassForms.RichFields.Hall
import GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import GaussianModel.SteinbergForms.Sheets.Reduction
import GaussianModel.RankTwo.Foundations.Weights.Cells
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Probability.Moments.SubGaussian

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
