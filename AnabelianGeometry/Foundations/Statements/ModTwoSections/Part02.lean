import Mathlib
import AnabelianGeometry.Foundations.Statements.ModTwoSections.Part01
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS
import AnabelianGeometry.Foundations.GaloisRepresentations.TowerPoints.FrobeniusFixedPoints

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoSections

open UnramifiedTowerFamily TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

section
variable {K : Type} [Field K]

def InertPlacePairs (S : Set (ValuationSubring K)) (W W₀ : Subgroup (HE.GK K)) (ι₀ : HE.GK K) : Type :=
  {p : W × W // ∃ u, Off S u ∧ HE.InertAt (ι₀ * p.1.1) u ∧ HE.act p.2.1 u = u}

def IsModTwoSectionDatum (S : Set (ValuationSubring K)) (W W₀ : Subgroup (HE.GK K)) (ι₀ : HE.GK K) : Prop :=
  S.Finite ∧ ContainsPlacesOverPrime 2 S ∧ IsOpen (W : Set (HE.GK K)) ∧ W ≤ W₀ ∧ W.relIndex W₀ = 2 ∧ ι₀ ∈ W₀ ∧ ι₀ ∉ W ∧
    (∃ u, Off S u ∧ HE.InertAt ι₀ u) ∧ (∀ i : HE.Cl K, i ^ 2 = -1 → ∀ g ∈ W₀, g i = i) ∧
    ModTwoCharacterCriterion {i : W | ∃ u, Off S u ∧ HE.InertAt i.1 u} (fun j : InertPlacePairs S W W₀ ι₀ => j.1.1) (fun j => j.1.2)

def SectionExtends (S : Set (ValuationSubring K)) {W : Subgroup (HE.GK K)} (W₀ : Subgroup (HE.GK K))
    (s : W →* TripodPairGroup K 2) : Prop :=
  ∃ s₀ : W₀ →* TripodPairGroup K 2, IsSectionInertiaCommuting 2 W₀ S s₀ ∧ ∀ (g : W) (g₀ : W₀), g.1 = g₀.1 → s₀ g₀ = s g

end

def ForNumberFieldSections (X : ∀ (K : Type) [Field K] [NumberField K] (_S : Set (ValuationSubring K))
    (W _W₀ : Subgroup (HE.GK K)) (_ι₀ : HE.GK K), (W →* TripodPairGroup K 2) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)) (W W₀ : Subgroup (HE.GK K))
    (ι₀ : HE.GK K), IsModTwoSectionDatum S W W₀ ι₀ → ∀ s : W →* TripodPairGroup K 2, IsSectionInertiaCommuting 2 W S s → X K S W W₀ ι₀ s

def pl : List (ℤ × ℤ) :=
  [(1, -10), (7, 2), (11, 6), (5, -6), (9, 4), (5, -8), (5, 8), (9, -4), (3, 10), (7, -2), (1, -6), (11, -6)]

end ModTwoSections
end G
end PadicSections
