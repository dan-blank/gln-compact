import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Profinite
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

instance towerPairGroup_isTopologicalGroup {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) :
    IsTopologicalGroup (TowerAutPairGroup l a) := isTopologicalGroup_towerAutPairGroup l a

namespace GenusZeroSpecialisation

def Canon0 (l : ℕ) {K : Type} [Field K] {n : ℕ} (hn : 3 ≤ n) (a : Fin n → Option (HE.Cl K))
    (ze : ℕ → HE.Cl K) (c : Fin n → (towerPairProj l a).ker) : Prop :=
  ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
    Over l a (a ⟨0, by omega⟩) W ∧ ∀ b, FrattiniFrame.IsCanonicalGeneratorAtLevel l b (ze b) W ((deckEquivTowerPairKer l a).symm (c ⟨0, by omega⟩))

end GenusZeroSpecialisation

end G
end PadicSections
