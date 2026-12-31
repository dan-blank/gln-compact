import Mathlib
import AnabelianGeometry.Foundations.Curves.Shafarevich.Statement
import AnabelianGeometry.Foundations.Curves.Shafarevich.IsomorphicReductions
import AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.QuotientMap
import AnabelianGeometry.Foundations.MagnusExpansion.NormalWordIndependence
import AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.CommutativeCharacter
import AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.LinearPolynomials
import AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.NormalWordOfMultiset
import AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.FaithfulAction
import AnabelianGeometry.Foundations.MagnusExpansion.DivisibleAbelianisation
import AnabelianGeometry.Foundations.MagnusExpansion.AugmentationNilpotent
import AnabelianGeometry.Foundations.MagnusExpansion.GeneratorsLinearPart
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.ConjugationGenerators
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.PencilDerivations
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.NormalFormDepthZero
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.MinorsAndRank
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.TwistedCocycleSymbols
import AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.AbsoluteGaloisGroup.Hermite
import AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Cyclotomic.FrobeniusPowers
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.RebasedAction
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Isomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.CuspGeneratorNontrivial
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.TowerRestriction
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.FrobeniusConjugation
import AnabelianGeometry.Foundations.FundamentalGroups.Sections.ConjugateStabilisers
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.WitnessLifting
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.AutomorphismPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Stabilisers
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.MalnormalStabilizers
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.CuspGroupLemmas
import AnabelianGeometry.Foundations.FundamentalGroups.OuterAction.DualNumberCocycle
noncomputable section
open Classical
namespace PadicSections.G.MaximalUnramifiedExtension
open PadicSections.B PadicSections.V
def Mx (Ω L A : Type) [Field Ω] [Field L] [Field A] [Algebra Ω L] [Algebra L A] : IntermediateField L A :=
  ⨆ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧ ShafarevichCurves.ActsFreelyOnPlaces Ω L E}, E.1
section
variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra (HE.Cl K) L] [Algebra L M]
def ct (L M : Type) [Field L] [Field M] [Algebra (HE.Cl K) L] [Algebra L M] : HE.Cl K →+* M := (algebraMap L M).comp (algebraMap _ L)
def IsFiniteGaloisLayer (Z : IntermediateField L M) : Prop := FiniteDimensional L Z ∧ IsGalois L Z
def IsSmoothActionFixing (F₀ : Set L) (H : Subgroup (HE.GK K)) (t : H →* RingAut M) : Prop := (∀ y, IsOpen {g | t g y = y}) ∧
  (∀ (g : H) c, t g (ct L M c) = ct L M (g.1 c)) ∧ ∀ g, ∀ a ∈ F₀, t g (algebraMap L M a) = algebraMap L M a
abbrev GaloisActionOnField (K M : Type) [Field K] [Field M] := (⊤ : Subgroup (HE.GK K)) →* RingAut M
end
def ForallFunctionFieldTowers (P : ∀ (K L M : Type) [Field K] [Field L] [Field M] [Algebra (HE.Cl K) L] [Algebra L M], ℕ → Set L → L → Prop) : Prop :=
  ∀ (l g : ℕ) (K F L A : Type) [Field K] [NumberField K] [Field F] [Field L] [Field A] [Algebra K F] [Algebra (HE.Cl K) L]
    [Algebra F L] [Algebra L A] (x : F), l.Prime → TowHyp K F L A → 2 ≤ g → IsGenus (HE.Cl K) L (g : ℤ) → Transcendental K x →
    P K L (Mx (HE.Cl K) L A) l (Set.range (algebraMap F L)) (algebraMap F L x)
end PadicSections.G.MaximalUnramifiedExtension
