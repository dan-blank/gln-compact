import Mathlib
import AnabelianGeometry.Foundations.Curves.KummerChains.Statement

noncomputable section

namespace PadicSections
namespace G
namespace ChainInvariant

open MoebiusChainField GenusZeroSpecialisation HR

variable {k : Type} [Field k]

def GeneratesRationalCoordinate (z : AlgebraicClosure (RatFunc k)) : Prop :=
  algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X ∈
    Subfield.closure (Set.range (algebraMap k (AlgebraicClosure (RatFunc k))) ∪ {z})

def PlacesOverPointsIffValueMem (l : ℕ) {n : ℕ} (a : Fin n → Option k) (z : AlgebraicClosure (RatFunc k))
    (hz : z ∈ (MarkedLineTower l a : IntermediateField _ _)) (S : Set (Option k)) : Prop :=
  ∀ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a),
    ((∃ i, Over l a (a i) W) ↔ ∃ c ∈ S, TowerPlaceHasValue W ⟨z, hz⟩ c)

def Inv (l : ℕ) {n : ℕ} (a : Fin n → Option k) (z : AlgebraicClosure (RatFunc k)) (S : Set (Option k)) : Prop :=
  ∃ hz : z ∈ (MarkedLineTower l a : IntermediateField _ _),
    S.Finite ∧ none ∈ S ∧ 3 ≤ S.ncard ∧ GeneratesRationalCoordinate z ∧ PlacesOverPointsIffValueMem l a z hz S

end ChainInvariant

open ChainInvariant MoebiusChainField GenusZeroSpecialisation HR

end G
end PadicSections
