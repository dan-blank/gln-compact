import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import AnabelianGeometry.Foundations.Curves.ResidueUnramified.CompositeValuation
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.StabiliserImage
import AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.ResidueCharacter
import AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import AnabelianGeometry.Foundations.Curves.GenericPoint.Evaluation
import AnabelianGeometry.Foundations.Curves.ResidueTower.Defs
import AnabelianGeometry.Foundations.Curves.SeparatingFunction.GaussCriterion
import AnabelianGeometry.Foundations.Valuations.ReductionData.Statements
import AnabelianGeometry.Foundations.Valuations.PlacesAbove.Finiteness
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ConjugatePlaceStabilizer
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.ChevalleyExtension
import AnabelianGeometry.Foundations.Valuations.GaloisTransitivity.Main
import AnabelianGeometry.Foundations.Curves.FixedPlaces.PlaceCount
import AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.RiemannRochGenus
import AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.CompositeValuation
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import AnabelianGeometry.Foundations.Curves.GoodReduction.GroupHypothesisTransport
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import AnabelianGeometry.Foundations.Families.TowerTransport.ValuationComap
import AnabelianGeometry.Foundations.Valuations.ResidueExtension.AbelianGalois
import AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import AnabelianGeometry.Foundations.Curves.UnramifiedKummer.PicardTorsion
import AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.LayerStatements
import AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.KummerCharacter
import AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.InertiaMovesRoot
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.InertiaOnUnits
import AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.StableRing
import AnabelianGeometry.Foundations.Curves.GenusMonotone.PrimeDegreeStep
import AnabelianGeometry.Foundations.Curves.KummerGenus.PicardClassMap
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.PrimePowerComposita
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02
import AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.RootIntegral
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Induction
import AnabelianGeometry.Foundations.Curves.SeparatingFunction.ProductValuation
import AnabelianGeometry.Foundations.Curves.SeparatingFunction.ConstantOnClasses
import AnabelianGeometry.Foundations.Curves.SeparatingFunction.CompositeValuation
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.GeneratorOverPowers
import AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.DecompositionLemmas
import AnabelianGeometry.Foundations.Curves.BoundedCoordinates.TraceStatements
import AnabelianGeometry.Foundations.Curves.FrobeniusTwists.SeparatingElement
import AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisDifferentials
import AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.ValuesAtPlaces
import AnabelianGeometry.Foundations.Curves.HenselNormLifting.RiemannRochLargeDegree
import AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor
import AnabelianGeometry.Foundations.Curves.FixedPlaces.DivisorValuation
import AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.ValuationRingExtension
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ExtensionComparison
import AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.GaloisRestrictionHom
import AnabelianGeometry.Foundations.Curves.GoodReduction.ResidueFieldIsomorphism
import AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G
namespace GoodReductionAlmostAll

open B TowerReductionStatements

def GaussGoodReductionExists : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∃ S₀ : Set (ValuationSubring K), S₀.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ →
  ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField u) Fb)
    (R : GoodReductionWithPlaces (HE.Cl K) u L Fb (Set.range S)), R.Gr.genus = g ∧ GaussL u t R.Gr.A ∧
    ∀ V : ValuationSubring L, GaussL u t V → V = R.Gr.A

def GaussRingUniqueDefectless : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∃ S₀ : Set (ValuationSubring K), S₀.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ →
  ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField u) Fb)
    (G : V.GoodRed (HE.Cl K) u L Fb), G.NoDefect ∧ G.genus = g ∧ GaussL u t G.A ∧
    ∀ V : ValuationSubring L, GaussL u t V → V = G.A

def GoodReductionOfMarkedCurve : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∃ S₁ : Set (ValuationSubring K), S₁.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₁ →
  ∀ (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField u) Fb] (G : V.GoodRed (HE.Cl K) u L Fb),
    G.NoDefect → G.genus = g → GaussL u t G.A →
    ∃ R : GoodReductionWithPlaces (HE.Cl K) u L Fb (Set.range S), R.Gr = G

theorem base_of (h12 : GaussRingUniqueDefectless) (h3 : GoodReductionOfMarkedCurve) : GaussGoodReductionExists := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK L A _ _ _ _ S hC t ht
  obtain ⟨S₀, hS₀, h0⟩ := h12 p l n g hp hl hpl hn ka K hK L A S hC t ht
  obtain ⟨S₁, hS₁, h1⟩ := h3 p l n g hp hl hpl hn ka K hK L A S hC t ht
  refine ⟨S₀ ∪ S₁, hS₀.union hS₁, fun u hu hb => ?_⟩
  obtain ⟨Fb, i1, i2, G, hnd, hg, hGa, hU⟩ := h0 u hu (fun h => hb (Or.inl h))
  obtain ⟨R, hR⟩ := h1 u hu (fun h => hb (Or.inr h)) Fb G hnd hg hGa
  subst hR
  exact ⟨Fb, i1, i2, R, hg, hGa, hU⟩

end GoodReductionAlmostAll
end G
end PadicSections
