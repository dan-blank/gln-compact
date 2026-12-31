import GaussianModel.LanglandsGroup.Models.Transfer
import GaussianModel.LanglandsGroup.Models.GL2
import GaussianModel.LanglandsGroup.Models.Isogeny
import GaussianModel.SteinbergRankThree.Congruence.BaseFields
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Congruence
import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.LiftToCover
import GaussianModel.SteinbergRankThree.Frobenius.HeckePolynomialRoot
import GaussianModel.SteinbergRankThree.Frobenius.Cover.Main
import GaussianModel.SteinbergRankThree.GaussPoints.Place.ValuedLimit
import GaussianModel.SteinbergRankThree.Separation.Contacts.VanishingDiagonals
import GaussianModel.SteinbergRankThree.Generation.Modules.FailingTests
import GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Basic
import GaussianModel.SteinbergRankThree.Frobenius.Radius.Defs
import GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.Inertia
import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.ClosingLemma
import GaussianModel.SteinbergRankThree.ArithmeticGroup.HoweMoore.Main
import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.FixedVertex
import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.ThickSimpleZeros
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.PowerOfSum
import GaussianModel.SteinbergRankThree.Surface.Flatness
import GaussianModel.SteinbergRankThree.Frobenius.Radius.Main
import GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.CoarseUltrapower
import GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.CanonicalPoint
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.Defs
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.BoundedExpressions
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Gaps
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.RandomSums
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.IsogenyExistence
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.SeparatingCharts
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Matching.MatchedPairs
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.FiniteDepth.DigitsWithDenominators
import GaussianModel.SteinbergRankThree.Separation.Orbit.Ideals
import GaussianModel.SteinbergRankThree.Frames.ExactModel.Defs
import GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.ReducedLimits
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.PatternCoordinates
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Functions
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.Jets
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.JetRanks
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Bezout.SectionProduct
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Model.FieldIndependence
import GaussianModel.SteinbergRankThree.Frames.ReaderField.Main
import GaussianModel.SteinbergRankThree.Generation.Transfer.Points
import GaussianModel.SteinbergRankThree.Surface.RankEquivalence.EqualRanks
import GaussianModel.SteinbergRankThree.Surface.RigidPoints.FixedLocus
import GaussianModel.SteinbergRankThree.Surface.RationalFrames.CauchyConvergence
import GaussianModel.SteinbergRankThree.Surface.RationalFrames.Symmetries
import GaussianModel.SteinbergRankThree.Frames.Lamination.Descent
import GaussianModel.SteinbergRankThree.Frames.ApproximateRationality
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.ProductErrors
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.DeepJetRank.VanishingFunctions
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.PassiveFactor.Basic
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.DeepJetRank.TileRanks
import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.WildToFlat
import GaussianModel.SteinbergRankThree.Descent.Recurrence.DistantTranslates
import GaussianModel.SteinbergRankThree.Picard.WildClass.Defs
import GaussianModel.SteinbergRankThree.Descent.Recurrence.Transport
import GaussianModel.SteinbergRankThree.Picard.IntersectionNumbers
import GaussianModel.SteinbergRankThree.Picard.Nets.Limit.LimitSheaves
import GaussianModel.SteinbergRankThree.Picard.Nets.Limit.SmallIdealPerturbation
import GaussianModel.SteinbergRankThree.Picard.SaturatedDiagonals
import GaussianModel.SteinbergRankThree.Picard.Nets.Coordinates
import GaussianModel.SteinbergRankThree.Picard.Nets.IntegralHomotopy
import GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LineDifferences
import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.Main
import GaussianModel.SteinbergRankThree.Picard.Modules.LimitTerms
import GaussianModel.SteinbergRankThree.Picard.Nets.Limit.MatchingIdealProduct
import GaussianModel.SteinbergRankThree.Picard.Minors.CupProduct
import GaussianModel.SteinbergRankThree.Picard.Minors.Spectral.CompactConvolution
import GaussianModel.SteinbergRankThree.Picard.Minors.CohomologyGrowth.ChamberProduct
import GaussianModel.SteinbergRankThree.Picard.Minors.CohomologyGrowth.SimplexHomotopy
import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.LogarithmicMetric
import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.NefRatios
import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.ProjectiveBundle
import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Norms.Main
import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.InvariantChoice.PiecewiseLinearTensors
import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Currents.Main
import GaussianModel.SteinbergRankThree.Surface.Rescaling
import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.FullFrames.Rescaling
import GaussianModel.SteinbergRankThree.LineBundles.Product.Odometer.DimensionMultiplicative
import GaussianModel.SteinbergRankThree.Picard.Modules.SignedSum
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SignedCorankSum
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Cancellation
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SingleFactor.FrameModuleSurjection
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule.NullSpace
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoRootBound
import GaussianModel.SteinbergRankThree.Picard.Modules.TorsionFree
import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.JetDimension
import GaussianModel.SteinbergRankThree.Picard.Nets.Relations.SpecialFibreEquations
import GaussianModel.SteinbergRankThree.Picard.Slices.Main
import GaussianModel.SteinbergRankThree.Picard.WildClass.Eigenvector.Eigencochain
import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Recurrence
import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Invariants.RankDifferences
import GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Colourings
import GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.StepCochainClass
import GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.Locality
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.TopFormProduct
import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.BundleLattices
import GaussianModel.SteinbergRankThree.LineBundles.WildField.RankFunctionImages
import GaussianModel.SteinbergRankThree.LineBundles.WildField.LimitSystem
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Adelic
import GaussianModel.LanglandsGroup.AutomorphicForms.Statement
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations
import GaussianModel.LanglandsGroup.AutomorphicForms.GL1
import GaussianModel.LanglandsGroup.AutomorphicForms.GL2
import GaussianModel.LanglandsGroup.AutomorphicForms.Motives.Representation
import GaussianModel.LanglandsGroup.AutomorphicForms.GL3.Trichotomy
import GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Main
import GaussianModel.SteinbergRankThree.Automorphic.RankinBound.Main
import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.MeanSquareConcentration
import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.SpectralTriples
import GaussianModel.SteinbergRankThree.Automorphic.LargeValues.DetectingPolynomial
import GaussianModel.SteinbergRankThree.Automorphic.Blocks.FunctionalEquation
import GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.Main

namespace LanglandsGroupTheory.Equipped
open GaussianFoundations GaussianFoundations.Integers Statement

variable [KeepsPrimes] [KeepsSteps] [HasSteadyGenerators] [NoNewCovers] [CountablyMany] [HasNeutralRetraction] [ConstantsDecide] {L : Lin} [World L]
  [large : Integers.Large L] (h : Equipped L) (Θ : Integers.Theta L) {E : Type} [Field E] [NumberField E] {α : Ideles.Place E → Multiset ℂ}
include h

theorem of_origins (k : ∀ O : SteinbergRankThree.Origin, Represents O.codes.Θ α) : Represents Θ α :=
  have ⟨O, copy⟩ := h.exists_origin large.swaps
  (copy.inherits.reaches (reaches_self (P := fun _ _ Θ => Represents Θ α) (k O))).represents h.hard Θ

theorem character (c : IsCharacter α) : Represents Θ α :=
  h.of_origins Θ fun O => represents_character (hasClassFields_ground O.codes (Classical.arbitrary _)) c

theorem cuspForm : IsCuspForm α → Represents Θ α := by
  rintro ⟨f, rfl⟩
  refine Reaches.represents ((h.reaches_traces f).mono ?_) h.hard Θ
  rintro _ _ _ _ ⟨_, _, _, _, rfl, t⟩
  exact represents_cuspForm t

end LanglandsGroupTheory.Equipped
