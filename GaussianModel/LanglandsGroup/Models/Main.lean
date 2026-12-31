import GaussianModel.LanglandsGroup.Models.Transfer
import GaussianModel.LanglandsGroup.Models.GL2
import GaussianModel.MaassForms.AdicConstants.Completion.FiniteExtension
import GaussianModel.SteinbergRankThree.Adic.SupportDisjointness
import GaussianModel.SteinbergRankThree.Adic.SaturatedComplete
import GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices
import GaussianModel.SteinbergRankThree.ArithmeticGroup.CocompactLattice
import GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalNorms
import GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling
import GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Denominators
import GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergFormLemmas
import GaussianModel.SteinbergRankThree.Shimura.Points
import GaussianModel.SteinbergRankThree.Labels.Leaves.Length
import GaussianModel.SteinbergRankThree.Labels.Approximate.Defs
import GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Main
import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.LocalArtinMap
import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.InducedEulerFactors
import GaussianModel.MaassForms.Descent.Defs
import GaussianModel.MaassForms.Descent.Separation.AsymptoticPoints
import GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Defs
import GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Existence
import GaussianModel.SteinbergRankThree.Adic.OperatorCalculus
import GaussianModel.MaassForms.TwoLegs.ExactSolutions.Main
import GaussianModel.MaassForms.TwoLegs.Boxes.BubblesAreBoxes
import GaussianModel.SteinbergRankThree.Line.Legs.Periods
import GaussianModel.MaassForms.TwoLegs.FixedLeg.FibreRestriction
import GaussianModel.MaassForms.Descent.Main
import GaussianModel.MaassForms.TwoLegs.Patterns.SolutionCount
import GaussianModel.MaassForms.TwoLegs.Square.Main
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Divisors
import GaussianModel.SteinbergRankThree.ConstantExtension.DivisorImages.Main
import GaussianModel.SteinbergRankThree.ConstantExtension.Twists.Main
import GaussianModel.SteinbergRankThree.ConstantExtension.Codes.PrimeCongruences
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Covers.GroupSurjective
import GaussianModel.SteinbergRankThree.Labels.RescaledLimit.OperatorLimits
import GaussianModel.MaassForms.AdicConstants.Completion.Embedding
import GaussianModel.Foundations.Statement.Nullstellensatz.GaloisSymmetry
import GaussianModel.Foundations.Nullstellensatz.Symmetry.Main
import GaussianModel.Foundations.Nullstellensatz.Gates.FixedFields
import GaussianModel.Foundations.Nullstellensatz.OrdinaryFields.Generation
import GaussianModel.Foundations.Nullstellensatz.OrdinaryFields.Embeddings
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.GenericPoints.SpecialPoints
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Chambers
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LoomisWhitney.GeneralSection
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower
import GaussianModel.Foundations.Laurent.Series.Scalars
import GaussianModel.MaassForms.Reduction.Valuation.LangtonLatticeIndex
import GaussianModel.MaassForms.Reduction.ValuationRanks.Lattices
import GaussianModel.MaassForms.Reduction.Valuation.Defs
import GaussianModel.SteinbergRankThree.Surface.RationalFrames.Configurations
import GaussianModel.Foundations.SlidingFunctions.Digits.LeadingDigits.Order
import GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.AbelianModel.Subquotients
import GaussianModel.SteinbergRankThree.LineBundles.WildField.ExactMaps
import GaussianModel.SteinbergRankThree.LineBundles.WildField.SymmetricSites
import GaussianModel.SteinbergRankThree.LineBundles.WildField.FactorExchanges.FromGenerators
import GaussianModel.SteinbergRankThree.LineBundles.WildField.DeFinetti
import GaussianModel.LanglandsGroup.AutomorphicForms.Statement
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations
import GaussianModel.LanglandsGroup.AutomorphicForms.GL1
import GaussianModel.LanglandsGroup.AutomorphicForms.GL2
import GaussianModel.LanglandsGroup.AutomorphicForms.Motives.FixedField
import GaussianModel.LanglandsGroup.AutomorphicForms.Motives.PrimeLabelsAgree
import GaussianModel.LanglandsGroup.AutomorphicForms.Motives.FrobeniusConjugates
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.BaseField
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
