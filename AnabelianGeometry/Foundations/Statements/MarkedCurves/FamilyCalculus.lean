import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerArbitraryGenus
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
import AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerExtensionAction
import AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.InertiaClosed
import AnabelianGeometry.Foundations.Curves.Chebotarev.Main
import AnabelianGeometry.Foundations.FieldTheory.KummerMatching.MatchingPolynomials
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.GaloisOpenSubgroupFixing
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FrobeniusAndInertia
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.InertiaKilled
import AnabelianGeometry.Foundations.FieldTheory.KummerTower.GaloisCorrespondence
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusOnConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.SubgroupFromParts
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusExtension
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.Limit
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobeniusExtension
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AbstractCalculus
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section CurveFamilyCalculus

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] {π : E →* HE.GK K}

structure FrobeniusWitness (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (m b : ℕ) where
  s : ValuationSubring (HE.Cl K)
  d : ℕ
  g : HE.GK K
  hs : s ∈ PL
  hg : g ∈ Gla m b
  hpow : ∀ j : ℕ, HE.act (g ^ j) s = s
  hFr : HE.Fr p g s d

variable {C : CurveFamilyAnyGenus p l n K π} {PL : Set (ValuationSubring (HE.Cl K))} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}
  {m b : ℕ}

def PtQ (C : CurveFamilyAnyGenus p l n K π) (s : ValuationSubring (HE.Cl K)) (V : ValuationSubring (C.L s)) : Prop :=
  V ≠ ⊤ ∧ (∀ c : kF (K := K) p, algebraMap _ (C.L s) c ∈ V) ∧ ∀ i, V ≠ (C.S s i).1

abbrev PtG (w : FrobeniusWitness C PL Gla m b) : Type := {V : ValuationSubring (C.L w.s) // PtQ C w.s V}

def valuationSubringMapEquiv {L : Type} [Field L] (σ : L ≃+* L) : ValuationSubring L ≃ ValuationSubring L where
  toFun V := V.comap σ.symm.toRingHom
  invFun V := V.comap σ.toRingHom
  left_inv V := by ext x; simp [ValuationSubring.mem_comap]
  right_inv V := by ext x; simp [ValuationSubring.mem_comap]

open Classical in
def frG (w : FrobeniusWitness C PL Gla m b) (d' : ℕ) : Equiv.Perm (PtG w) :=
  if h : ∀ V, PtQ C w.s V ↔ PtQ C w.s (valuationSubringMapEquiv (C.tr (w.g ^ (d' / w.d)) w.s w.s (w.hpow _)) V) then
    Equiv.subtypeEquiv (valuationSubringMapEquiv (C.tr (w.g ^ (d' / w.d)) w.s w.s (w.hpow _))) h
  else 1

def DgG (w : FrobeniusWitness C PL Gla m b) : Set ℕ := {d' | ∃ j, 1 ≤ j ∧ d' = w.d * j ∧ w.g ^ j ∈ Gla m b}

variable (C PL Gla m b) in
def CurveFamilyPointData : FrobeniusPointData where
  I := FrobeniusWitness C PL Gla m b
  Pt := PtG
  Dg := DgG
  fr := frG

end CurveFamilyCalculus


end HR
end G
end PadicSections
