import Mathlib
import AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.KrullTopology
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FunctionModule
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootResidue
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.FrobeniusOrbits
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootMultiplicity
import AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.FourierParseval
import AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.ResidueFields
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.IntegralNeighbourhood
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeHomomorphism
import AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main
import AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.InducedAutomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedField
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.TameInertiaElement
import AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.MissedPlaces
import AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.FiniteLevels
import AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GeometricAutomorphisms
import AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import AnabelianGeometry.Foundations.Curves.Chebotarev.ClassCountStatements
import AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.Main
import AnabelianGeometry.Foundations.Curves.InvariantDivisorDegree.SchmidtMain
import AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import AnabelianGeometry.Foundations.Curves.ChebotarevDegree.ConstantExtension
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusOnConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobeniusExtension
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import AnabelianGeometry.Foundations.Curves.UnramifiedCovers.IntermediateCover
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.DegreeOnePlace
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.Constants
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerUnramified
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree
import AnabelianGeometry.Foundations.Curves.CartierOperator.LocalDifferentials
import AnabelianGeometry.Foundations.Curves.CartierOperator.KernelAndOrders
import AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.OrderMultiplicative
import AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Main
import AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.LatticePrincipalIdealRing
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueField
import AnabelianGeometry.Foundations.Curves.PointSplitting.ValuationRingLocalization
import AnabelianGeometry.Foundations.Curves.FunctionFieldData.Defs
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational
import AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.CongruenceApproximation
import AnabelianGeometry.Foundations.Statements.DigitWordLemma.GenerationData
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.FixingSubgroupIndex
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.StableSubfield
import AnabelianGeometry.Foundations.Curves.SClassGroup.Finite
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.PicardTorsionComparison
import AnabelianGeometry.Foundations.Analysis.Equidistribution.WeylCriterion
import AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PoleFiltration
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityExistence
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree02
import AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.ConjugacyAndApproximation
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AbstractCalculus
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismGroups.PointwiseTopology
import AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FiniteAutomorphismOrder
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ThreePointRigidity
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FixedCoefficientsMem

open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem closed_k (k : FinitePadicSubfield l) : IsClosed (k.1 : Set ℂ_[l]) := by
  let S : Submodule ℚ_[l] ℂ_[l] := k.1.toSubalgebra.toSubmodule
  haveI : FiniteDimensional ℚ_[l] S := k.2
  exact (S.complete_of_finiteDimensional).isClosed

theorem mem_of_fixed (hAx : PadicSections.G.SectionDatumSenTheory.AxLemma₄) (k : FinitePadicSubfield l) (x : ℂ_[l]) (hx : ∀ σ, IsIsometryFixingField k σ → σ x = x) : x ∈ k.1 := by
  obtain ⟨c, hc⟩ := hAx l
  have halg : Algebra.IsAlgebraic ℚ_[l] k.1 := by have := k.2; infer_instance
  suffices hcl : x ∈ closure (k.1 : Set ℂ_[l]) by rwa [(closed_k k).closure_eq] at hcl
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hΔ : 0 < ε / (2 * (|c| + 1)) := by positivity
  obtain ⟨y, hy, hxy⟩ := hc k.1 halg x _ hΔ (fun σ hσ hf => by
    rw [hx σ ⟨hσ, hf⟩, sub_self, norm_zero]; exact hΔ.le)
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm]
  have h1 : c * (ε / (2 * (|c| + 1))) ≤ |c| * (ε / (2 * (|c| + 1))) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hΔ.le
  have h2 : |c| * (ε / (2 * (|c| + 1))) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg c]
  linarith
