import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.KrullTopology
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.PrimeFieldConstants
import AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FunctionModule
import AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.IntegralValuePower
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence
import AnabelianGeometry.Foundations.FieldTheory.FiniteConstantFields.MinimalPolynomialCoefficients
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.SeparableRoots
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootMultiplicity
import AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.FourierParseval
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteInteger
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import AnabelianGeometry.Foundations.Valuations.InertiaElements.InertiaClosed
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part01
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part02
import AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.IntegralNeighbourhood
import AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.FunctionField
import AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ConjugateSecond
import AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.RootsOfUnityConstant
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Frobenius
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerRoots
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedField
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.DivisibleOfFixed
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.DifferentialForms.PicardDivisibility
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.ClassMapInjective
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.FromFunctionField
import AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.MissedPlaces
import AnabelianGeometry.Foundations.Valuations.KummerChebotarev.ValuationExtension
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Constants
import AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.FiniteLevels
import AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GeometricAutomorphisms
import AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.InertiaReduction
import AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerExtensionAction
import AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.InertiaClosed
import AnabelianGeometry.Foundations.Curves.Chebotarev.Main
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

open Pointwise

namespace PadicSections
namespace G
namespace HR

open B

section LawG

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def IsInertiaMarking {n : ℕ} (F : Subgroup E) (c : Fin n → F) (l : ℕ) (S : Fin n → HPlace k L)
    (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F) : Prop :=
  ∀ i, ∃ W : towerPlace k L A l (Set.range S), twOverSet k L {S i} _ W.1 ∧
    ∃ f : F, (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure

def MarkingIntertwinesConj {n : ℕ} (F : Subgroup E) (l : ℕ) (S : Fin n → HPlace k L)
    (ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S)) (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F)
    (e : E) : Prop :=
  ∀ σ σ', twIsConj ph σ σ' → ((al σ' : F) : E) = e * (al σ : E) * e⁻¹

def KeepsS {n : ℕ} (l : ℕ) (S : Fin n → HPlace k L)
    (ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S)) : Prop :=
  ∀ i (W : ValuationSubring (twT k L A l (Set.range S))),
    twOverSet k L {S i} _ W ↔ twOverSet k L {S i} _ (W.comap ph.toRingHom)

def IsHyperbolicCurveData (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {n : ℕ} (g : ℕ)
    (S : Fin n → HPlace k L) : Prop :=
  IsFunField k L ∧ IsGenus k L (g : ℤ) ∧ Function.Injective S ∧ twHypS (Set.range S) ∧ IsAlgClosed A ∧
    Algebra.IsAlgebraic L A

end LawG

end HR
end G
end PadicSections
