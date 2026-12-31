import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.OuterAction.GeneralBase
import AnabelianGeometry.Foundations.Statements.PointsAtInertPlaces.Part06
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.Statements
import AnabelianGeometry.Foundations.Curves.TowerPoints.Chains

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineOuterAction

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0

def G1 : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ → (l : ClosureResidueField u) ≠ 0 →
    Function.Injective (abar u a) → ∃ p f : ℕ, Good p l u a ∧ 1 ≤ f ∧ GenusZeroNumberField.nrm u = p ^ f

def I1 : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (n : ℕ) (hn : 3 ≤ n) (S : Set (ValuationSubring K)) (a : Fin n → Option (HE.Cl K)) (ze : ℕ → HE.Cl K)
    (c : Fin n → (towerPairProj l a).ker), ContainsPlacesOverPrime l S → PtNorm a → Fixed a → IsCompatiblePrimitiveRootsOfUnity l ze →
    CuspsGenerateInertia l a c → Canon0 l hn a ze c →
    (∀ u : ValuationSubring (HE.Cl K), Off S u → Function.Injective (abar u a)) →
  InertiaInnerOutside (towerPairProj l a) S ∧
    ∀ u : ValuationSubring (HE.Cl K), Off S u → GenusZeroFrobeniusCriterion.FrO l hn (towerPairProj l a) c ze u (abar u a)

end PuncturedLineOuterAction
end G
end PadicSections
