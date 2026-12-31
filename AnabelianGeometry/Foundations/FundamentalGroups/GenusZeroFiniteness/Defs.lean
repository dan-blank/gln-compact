import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.TripodExampleStatement
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Fin0

open B HR GenusZeroSpecialisation

variable {K : Type} [Field K]

def ContainsPlacesOverPrime (l : ℕ) (S : Set (ValuationSubring K)) : Prop :=
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → (l : ClosureResidueField u) = 0 → HE.below u ∈ S

abbrev TM (K : Type) [Field K] (l : ℕ) := MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K)

abbrev TripodPairGroup (K : Type) [Field K] (l : ℕ) := TowerAutPairGroup l (GenusZeroFrobeniusCriterion.a3 K)

abbrev Tpi (K : Type) [Field K] (l : ℕ) : TripodPairGroup K l →* HE.GK K := towerPairProj l (GenusZeroFrobeniusCriterion.a3 K)

def PreservesValuationSubring {l : ℕ} (e : TripodPairGroup K l) (V : ValuationSubring (TM K l)) : Prop :=
  ∀ y, e.1.2 y ∈ V ↔ y ∈ V

def IsSectionInertiaCommuting (l : ℕ) (W : Subgroup (HE.GK K)) (S : Set (ValuationSubring K)) (s : W →* TripodPairGroup K l) : Prop :=
  Continuous s ∧ (∀ g, Tpi K l (s g) = g) ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ i : W, HE.InertAt (i : HE.GK K) u →
    ∀ f ∈ (Tpi K l).ker, s i * f = f * s i

end Fin0

end G
end PadicSections
