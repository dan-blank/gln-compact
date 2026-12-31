import AnabelianGeometry.Foundations.Assembly.WeakChebotarevDischarged.Main
import AnabelianGeometry.Foundations.Curves.Chebotarev.Main
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import AnabelianGeometry.Foundations.Valuations.InertiaLifting.Main
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.DecompositionGroupOrder
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.DegreeOnePlace
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.IndexPrimeToP
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.Constants
import AnabelianGeometry.Foundations.Curves.KummerHurwitz.PositiveCharacteristic
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.RationalPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.OrderMultiplicative
import AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Main
import AnabelianGeometry.Foundations.Curves.DoubleCovers.Equivariance
import AnabelianGeometry.Foundations.Curves.CharTwoPointCount.FixedPointSum
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.MinpolyPartition
import AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.Count
import AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.MonicModel
import AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.PlaceAtInfinityUnique
import AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.GaloisAction
import AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.LatticePrincipalIdealRing
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.RootOfUnityLiftUnique
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.FixedPlaceCount
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.InnerSum
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.RootCount
import AnabelianGeometry.Foundations.FieldTheory.CharacterSums.MonicSums
import AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.FamilyPolynomial
import AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.Torsion
import AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.ResidueMap
import AnabelianGeometry.Foundations.Curves.AffinePoints.DedekindDomain
import AnabelianGeometry.Foundations.Curves.AffinePoints.Localisation
import AnabelianGeometry.Foundations.Curves.AffinePoints.KernelMaximal
import AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.TeichmuellerValue
import AnabelianGeometry.Foundations.RigidGeometry.DworkTraceBaseChange.Main
import AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.IntegralElements
import AnabelianGeometry.Foundations.Algebra.Hensel.NilpotentIdeal
import AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.LiftedEndomorphism
import AnabelianGeometry.Foundations.RigidGeometry.DworkTrace.BlockTrace
import AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.ClosedUnitBall
import AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisAction
import AnabelianGeometry.Foundations.Valuations.Extensions.UnitsInExtension
import AnabelianGeometry.Foundations.FormalGeometry.FilteredWittModules.StablePart
import AnabelianGeometry.Foundations.FormalGeometry.FilteredWittModules.WordOperators
import AnabelianGeometry.Foundations.LocalFields.TeichmullerRoots.DistinctResidues
import AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PsiOnPolynomials
import AnabelianGeometry.Foundations.Algebra.PsiOperator.GeneratorBound
import AnabelianGeometry.Foundations.Algebra.WittLift.PowerSpan
import AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.FiltrationMap
import AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.TransitionOnLifts
import AnabelianGeometry.Foundations.LocalFields.WittRing.Basis
import AnabelianGeometry.Foundations.LocalFields.Teichmuller.Lift
import AnabelianGeometry.Foundations.Curves.PointSplitting.ValuationRingLocalization
import AnabelianGeometry.Foundations.FieldTheory.GaloisModel.Statement
import AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.FrobeniusDecomposition
import AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.CeilingMapStatements
import AnabelianGeometry.Foundations.Curves.IntegralClosureLift.LiftIntegral
import AnabelianGeometry.Foundations.Valuations.UnipotenceAtPlaces.Main
import AnabelianGeometry.Foundations.Algebra.SaturatedModules.LocalizationAtPrime
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteZerosPoles
import AnabelianGeometry.Foundations.Valuations.PlacesAbove.Finiteness
import AnabelianGeometry.Foundations.Curves.GaloisSymmetry.NonconstantHasPlace
import AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Defs
import AnabelianGeometry.Foundations.PadicGroups.Logarithm.PowerRoots
import AnabelianGeometry.Foundations.PadicGroups.Logarithm.LatticeConjugation
import AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.CongruenceApproximation
import AnabelianGeometry.Foundations.Families.IdempotentTower.AdicLift
import AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Hypotheses
import AnabelianGeometry.Foundations.Algebra.WordCompression.WordImage
import AnabelianGeometry.Foundations.Statements.DigitWordLemma.GenerationData
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.NormEstimate
import AnabelianGeometry.Foundations.Combinatorics.CutWords.CutProductWord
import AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RankOneCoefficient
import AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.LevelReduction
import AnabelianGeometry.Foundations.Combinatorics.CutWords.PatternPositions
import AnabelianGeometry.Foundations.Lattices.MinimalRank.WittMatrices
import AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.TraceSwap
import AnabelianGeometry.Foundations.Families.IdempotentTower.RestrictedOperator
import AnabelianGeometry.Foundations.Lattices.IdempotentConjugation.PrimitiveVector
import AnabelianGeometry.Foundations.LinearAlgebra.CharacteristicPolynomial.ConstantRankPowers
import AnabelianGeometry.Foundations.Lattices.MinimalRank.LineScalar
import AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.TracePowerRoots
import AnabelianGeometry.Foundations.Lattices.WordOperators.WordDecomposition
import AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.Main
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Positions
import AnabelianGeometry.Foundations.Combinatorics.DigitUnionBound.ExceptionalFraction
import AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.ConditionalEquidistribution
import AnabelianGeometry.Foundations.Combinatorics.DigitSums.LetterPairs
import AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.Transport
import AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.Main
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Lemmas
import AnabelianGeometry.Foundations.Curves.ConstantExtension.BaseChangeIsomorphism
import AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.NormFixedByFrobenius
import AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.ConstantsEmbedding
import AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.InertiaFixes
import AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.GaloisSubfield
import AnabelianGeometry.Foundations.FieldTheory.CompatibleExponents.PrimePowerMinusOne
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Existence
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.OrbitSum
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.PlacesAbove
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.DivisorBijection
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.FixingSubgroupIndex
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.StableSubfield
import AnabelianGeometry.Foundations.Curves.SClassGroup.Finite
import AnabelianGeometry.Foundations.GaloisCohomology.UnramifiedKummerTheory.FixedElementsInseparable
import AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction
import AnabelianGeometry.Foundations.Algebra.SparseExponentFamilies.Main
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.GeneratorOverPowers

noncomputable section

namespace PadicSections
namespace G
namespace HomH

open HE

variable {K L : Type} [Field K] [Field L]

def PlH (si : GK K →* GK L) : Prop :=
  ∃ RR : ValuationSubring (Cl L), (∀ g x, si g x ∈ RR ↔ x ∈ RR) ∧
    ∃ pi : RR →+* Cl K, IsLocalHom pi ∧
      ∀ g (x : RR) (h : si g (x : Cl L) ∈ RR), pi ⟨_, h⟩ = g (pi x)

def DegH (p l : ℕ) (si : GK K →* GK L) : Prop :=
  ∃ (L' : IntermediateField L (Cl L)) (xs : Finset (Cl L)), FiniteDimensional L L' ∧
    (∀ x ∈ xs, x ∈ L' ∧ x ≠ 0) ∧
    ∀ g : GK K, IsProLElement l g → (∀ y ∈ L', si g y = y) → (∀ y ∈ kSet (K := L) p, si g y = y) →
      (∀ x ∈ xs, ∀ (a : ℕ) (y : Cl L), y ^ (l ^ a) = x → si g y = y) → si g = 1

def GaloisHomDatumExists : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (L : Type) [Field L] [CharP L p], (∃ s : Finset L, Subfield.closure (s : Set L) = ⊤) →
  ∀ si : GK K →* GK L, Continuous si →
  ∀ j : Cl L → Cl K, ConstIso p j → (∀ g, ∀ c ∈ kSet (K := L) p, j (si g c) = g (j c)) →
    ∃ D : Datum K, DensityEvaluationRootConditions p l D ∧ (HasStableValuationRing D → PlH si) ∧ (DegreeCondition p l D → DegH p l si)

def FgFun : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], B.IsFunField k F →
    (∃ s : Finset k, Subfield.closure (s : Set k) = ⊤) → ∃ s : Finset F, Subfield.closure (s : Set F) = ⊤

def HomSet (p : ℕ) (si : GK K →* GK L) : Prop :=
  Continuous si ∧ IsOpen (Set.range si) ∧
    ∃ j : Cl L → Cl K, ConstIso p j ∧ ∀ g, ∀ c ∈ kSet (K := L) p, j (si g c) = g (j c)

def GaloisHomPlaceCase : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (kb L : Type) [Field kb] [Finite kb] [CharP kb p] [Field L] [Algebra kb L], B.IsFunField kb L →
  ∀ si : GK K →* GK L, HomSet p si → PlH si → ∃ pi : Cl L →+* Cl K, ∀ g x, pi (si g x) = g (pi x)

def HomNoDeg : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (kb L : Type) [Field kb] [Finite kb] [CharP kb p] [Field L] [Algebra kb L], B.IsFunField kb L →
  ∀ si : GK K →* GK L, HomSet p si → ∀ l, l.Prime → l ≠ p → ¬ DegH p l si

def IsBirationalSectionSetting {K L : Type} [Field K] [Field L] [Algebra K L] (ι : Cl K →+* Cl L) (si : GK K →* GK L) :
    Prop :=
  B.IsFunField K L ∧ (∃ x : L, Transcendental K x ∧ Algebra.IsSeparable (IntermediateField.adjoin K {x}) L) ∧
    (∀ a : K, ι (algebraMap K (Cl K) a) = algebraMap L (Cl L) (algebraMap K L a)) ∧
    Continuous si ∧ ∀ g x, si g (ι x) = ι (g x)

def SectionFixesValuationRing (p : ℕ) {K L : Type} [Field K] [Field L] [Algebra K L] (ι : Cl K →+* Cl L)
    (si : GK K →* GK L) : Prop :=
  ∃ RR : ValuationSubring (Cl L), RR ≠ ⊤ ∧ (∀ x, ι x ∈ RR) ∧ (∀ g x, si g x ∈ RR ↔ x ∈ RR) ∧
    ∀ y : L, algebraMap L (Cl L) y ∈ RR → ∃ (n : ℕ) (c : K),
      RR.valuation (algebraMap L (Cl L) y ^ (p ^ n) - algebraMap L (Cl L) (algebraMap K L c)) < 1

def BirationalSectionConstantsMatch : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Type) [Field L] [Algebra K L] (ι : Cl K →+* Cl L) (si : GK K →* GK L), IsBirationalSectionSetting ι si →
    ∃ j : Cl L → Cl K, ConstIso p j ∧ ∀ g, ∀ c ∈ kSet (K := L) p, j (si g c) = g (j c)

def BirationalSectionNotDeg : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Type) [Field L] [Algebra K L] (ι : Cl K →+* Cl L) (si : GK K →* GK L), IsBirationalSectionSetting ι si →
    ∀ l, l.Prime → l ≠ p → ¬ DegH p l si

def BirationalSectionPlaceCase : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Type) [Field L] [Algebra K L] (ι : Cl K →+* Cl L) (si : GK K →* GK L), IsBirationalSectionSetting ι si →
    PlH si → SectionFixesValuationRing p ι si

structure Leaves : Prop where
  dat : GaloisHomDatumExists
  fg : FgFun
  galoisHomPlaceCase₂ : GaloisHomPlaceCase
  homNoDeg : HomNoDeg
  sectionConstantsMatch : BirationalSectionConstantsMatch
  sectionPlaceCase : BirationalSectionPlaceCase
  sectionNotDeg : BirationalSectionNotDeg

end HomH
end G
end PadicSections
