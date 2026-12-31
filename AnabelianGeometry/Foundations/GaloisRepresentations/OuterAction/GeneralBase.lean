import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.CoordinateChange
import AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Gluing
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineOuterAction

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0

def IsOuterActionDatum (l : ℕ) {K : Type} [Field K] (S : Set (ValuationSubring K)) {n : ℕ} {E : Type} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ GenusZeroNumberField.Keeps π c ∧ InertiaInnerOutside π S ∧
    ∀ u : ValuationSubring (HE.Cl K), Off S u → FrAt l π c u

def IsPuncturedLineGroup₂ (l : ℕ) {K : Type} [Field K] {n : ℕ} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (a : Fin n → Option (HE.Cl K)) :
    Prop :=
  PtNorm a ∧ Fixed a ∧ ∃ c0 : Fin n → (towerPairProj l a).ker, CuspsGenerateInertia l a c0 ∧
    ∃ Ps : E ≃ₜ* TowerAutPairGroup l a, (∀ e, towerPairProj l a (Ps e) = π e) ∧
      ∀ i, ∃ f : (towerPairProj l a).ker,
        (fun x : π.ker => Ps (x : E)) '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) =
          (fun x : (towerPairProj l a).ker => (f : TowerAutPairGroup l a) * x * (f : TowerAutPairGroup l a)⁻¹) ''
            (GenusZeroNumberField.KernelMarkedClosure (towerPairProj l a).ker c0 i : Set (towerPairProj l a).ker)

def Geo (l : ℕ) (K : Type) [Field K] (S : Set (ValuationSubring K)) (X : Set (HE.Cl K)) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker), IsOuterActionDatum l S π c →
  ∃ a : Fin n → Option (HE.Cl K), IsPuncturedLineGroup₂ l π c a ∧ (∀ i : Fin n, 3 ≤ i.1 → ∃ x ∈ X, a i = some x) ∧
    ∀ a' : Fin n → Option (HE.Cl K), IsPuncturedLineGroup₂ l π c a' → a' = a

end PuncturedLineOuterAction
end G
end PadicSections
