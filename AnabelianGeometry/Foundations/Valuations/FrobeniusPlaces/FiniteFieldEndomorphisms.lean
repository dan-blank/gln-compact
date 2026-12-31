import AnabelianGeometry.Foundations.Curves.Chebotarev.Main
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import AnabelianGeometry.Foundations.Valuations.InertiaLifting.Main
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.DecompositionGroupOrder
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.DegreeOnePlace
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.IndexPrimeToP
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.Constants
import AnabelianGeometry.Foundations.Curves.KummerHurwitz.PositiveCharacteristic
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.OrderMultiplicative
import AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Main
import AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.LatticePrincipalIdealRing
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.RootOfUnityLiftUnique
import AnabelianGeometry.Foundations.Curves.AffinePoints.DedekindDomain
import AnabelianGeometry.Foundations.LocalFields.TeichmullerRoots.DistinctResidues
import AnabelianGeometry.Foundations.LocalFields.WittRing.Basis
import AnabelianGeometry.Foundations.LocalFields.Teichmuller.Lift
import AnabelianGeometry.Foundations.Curves.PointSplitting.ValuationRingLocalization
import AnabelianGeometry.Foundations.Algebra.SaturatedModules.LocalizationAtPrime
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteZerosPoles
import AnabelianGeometry.Foundations.Valuations.PlacesAbove.Finiteness
import AnabelianGeometry.Foundations.Curves.GaloisSymmetry.NonconstantHasPlace
import AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Defs
import AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.CongruenceApproximation
import AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Hypotheses
import AnabelianGeometry.Foundations.Statements.DigitWordLemma.GenerationData
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.NormEstimate
import AnabelianGeometry.Foundations.Lattices.MinimalRank.LineScalar
import AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.TracePowerRoots
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Lemmas
import AnabelianGeometry.Foundations.Curves.ConstantExtension.BaseChangeIsomorphism
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Existence
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.FixingSubgroupIndex
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.StableSubfield
import AnabelianGeometry.Foundations.Curves.SClassGroup.Finite
import AnabelianGeometry.Foundations.GaloisCohomology.UnramifiedKummerTheory.FixedElementsInseparable
import AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.GeneratorOverPowers
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.PeriodicPointValues
import AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.PicardTorsionComparison
import AnabelianGeometry.Foundations.Valuations.KummerChebotarev.ValuationExtension
import AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.TorsionModule
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction
import AnabelianGeometry.Foundations.Analysis.Equidistribution.WeylCriterion
import AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.MiddleDigitWords
import AnabelianGeometry.Foundations.Algebra.PsiTorsion.TorsionCriterion
import AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PoleFiltration
import AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.Specialisation
import AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Defs
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Statement
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityExistence
import AnabelianGeometry.Foundations.Curves.CharTwoPointCount.PolynomialCharacter
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree02
import AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.ConjugacyAndApproximation
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.KrullTopology
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.PrimeFieldConstants
import AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FunctionModule
import AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.IntegralValuePower
import AnabelianGeometry.Foundations.FieldTheory.FiniteConstantFields.MinimalPolynomialCoefficients
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.SeparableRoots
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootMultiplicity
import AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.FourierParseval
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteInteger
import AnabelianGeometry.Foundations.Valuations.InertiaElements.InertiaClosed
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part01
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part02
import AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.FunctionField
import AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ConjugateSecond
import AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.RootsOfUnityConstant
import AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Frobenius
import AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.MissedPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.FiniteLevels
import AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GeometricAutomorphisms
import AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.InertiaReduction
import AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerExtensionAction
import AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.InertiaClosed
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.NormDegree
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.Statements
import AnabelianGeometry.Foundations.FieldTheory.KummerMatching.MatchingPolynomials
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.GaloisOpenSubgroupFixing
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FrobeniusAndInertia
import AnabelianGeometry.Foundations.Valuations.FrobeniusStabilizer.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.InertiaKilled
import AnabelianGeometry.Foundations.FieldTheory.KummerTower.GaloisCorrespondence
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusOnConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.SubgroupFromParts
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusExtension
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.Limit
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobeniusExtension

noncomputable section

namespace PadicSections
namespace G
namespace FiniteConstantFieldAction

open HE

theorem finite_subfield_end_eq_pow_card {E : Type} [Field E] (A B : Subfield E) (hAB : A ≤ B) [Finite B] (δ : E →+* E)
    (hδB : ∀ c ∈ B, δ c ∈ B) (hδA : ∀ c ∈ A, δ c = c) :
    ∃ a : ℕ, ∀ c ∈ B, δ c = c ^ (Nat.card A ^ a) := by
  classical
  let _ : Algebra A B := (Subfield.inclusion hAB).toAlgebra
  have : Finite A := Finite.of_injective _ (Subfield.inclusion hAB).injective
  let _ : Fintype A := Fintype.ofFinite A
  let δB : B →ₐ[A] B :=
    { toFun := fun c => ⟨δ c, hδB c c.2⟩
      map_one' := Subtype.ext (map_one δ)
      map_mul' := fun x y => Subtype.ext (map_mul δ _ _)
      map_zero' := Subtype.ext (map_zero δ)
      map_add' := fun x y => Subtype.ext (map_add δ _ _)
      commutes' := fun r => Subtype.ext (hδA r r.2) }
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow A B).2 δB
  refine ⟨n.1, fun c hc => ?_⟩
  have h1 := congrArg (fun f : B →ₐ[A] B => ((f ⟨c, hc⟩ : B) : E)) hn
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at h1
  rw [Nat.card_eq_fintype_card]
  calc δ c = ((δB ⟨c, hc⟩ : B) : E) := rfl
    _ = _ := h1.symm
    _ = c ^ (Fintype.card A ^ n.1) := by simp

variable {K : Type} [Field K]

end FiniteConstantFieldAction
end G
end PadicSections
