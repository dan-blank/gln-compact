import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.BaseExtension
import GaussianModel.SteinbergRankThree.Descent.Flat.GenericJets.Normalisation
import GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Defs
import GaussianModel.SteinbergRankThree.Descent.Flat.Defs
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Cover.SparseSubsystems
import GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Relations.GrowthTransfer
import GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Growth.Main
import GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.HullGrowth.MacaulayBound
import GaussianModel.SteinbergRankThree.HodgeIndex.Padding.SubsystemDimensions
import GaussianModel.MaassForms.AnchoredMultipliers.Sheaves.Subsystems
import GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Translates
import GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.Defs
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.FullSystems.Basic
import GaussianModel.SteinbergRankThree.Surface.Uniqueness.WidthAdditivity
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Main
import GaussianModel.SteinbergRankThree.Descent.Flat.Ultraproduct.Representatives.Classes
import GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.SemistableExtensions
import GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Points.Complement
import GaussianModel.Foundations.Nullstellensatz.Spectral.Measure
import GaussianModel.RankTwo.Algebraicity.Blinding.FlatPoints
import GaussianModel.RankTwo.Algebraicity.Blinding.PointLaw
import GaussianModel.Foundations.Nullstellensatz.Shadow.Limit
import GaussianModel.MaassForms.RichFields.GenericMaps
import GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Powers.RankSemiring
import GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Slabs.Image
import GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Slabs.Grading
import GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Powers
import GaussianModel.SteinbergRankThree.HodgeIndex.Padding.WideVolume
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.TypicalPiece
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Twist.Main
import GaussianModel.SteinbergRankThree.Descent.Walls.FiltrationProducts
import GaussianModel.SteinbergRankThree.Descent.Walls.IdealCut.Trace
import GaussianModel.SteinbergRankThree.Descent.Walls.MeanSlope
import GaussianModel.RankTwo.Descent.Classes.Order
import GaussianModel.SteinbergRankThree.Descent.Walls.IdealCut.ExponentialMoments.IsomorphicSubsystems
import GaussianModel.SteinbergRankThree.Descent.Walls.Kernel.SlopeRefinement
import GaussianModel.SteinbergRankThree.Descent.Walls.Graded.DominantSubquotient
import GaussianModel.SteinbergRankThree.Descent.Walls.Twist.Sections
import GaussianModel.SteinbergRankThree.Descent.Walls.HeightDescent.FieldChain
import GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Main
import GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.Main
import GaussianModel.SteinbergRankThree.Descent.Tower.Holder.LipschitzBumps
import GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Main
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.LineBundleJets
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.FatPointBaseChange
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.NefDifference
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.ClassLimit
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.JetTails.Main
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.CommonClass.HighPowerJets
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.BallIdeals
import GaussianModel.SteinbergRankThree.Descent.Tower.Holder.LipschitzBumps
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.Nagata.ExpectedVolume
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.NefHeight
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.SubsheafSections.Kernel
import GaussianModel.SteinbergRankThree.HodgeIndex.Untwisting.KernelProduct
import GaussianModel.SteinbergRankThree.HodgeIndex.DimensionCount.Bogomolov
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.IndependentCopies
import GaussianModel.SteinbergRankThree.Picard.Defs
import GaussianModel.SteinbergRankThree.Picard.AdicFieldExtensions
import GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.HardSubspaces

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Hodge RankTwoForms.Hybrid Finsupp

def OrderedCopies.comp {B K F : Lin} [Tensor B] [Tensor K] [Tensor F] {e : SitedFieldEmbedding K F} {n} (C : OrderedCopies e n) (f : SitedFieldEmbedding B K) (g : SitedFieldEmbedding K B)
    (h : f.comp g = .id K) : OrderedCopies (e.comp f) n :=
  { C with
    low_mem := fun j l _ _ X => C.low_mem j l (f X)
    view := fun j l => by
      obtain ⟨I, 𝒰, σ, a, b⟩ := C.view j l
      refine ⟨I, 𝒰, σ, a, fun m => ?_⟩
      obtain ⟨Y, y⟩ := b m
      obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
      refine ⟨g.upow 𝒰 (ulim 𝒰 Y), .trans ?_ y⟩
      simp only [SitedFieldEmbedding.uprod_ultralimit]
      exact congrArg _ (funext fun i => congrArg (e ·) (fEmb_congr h (Y i))) }

end SteinbergRankThree.Descent
