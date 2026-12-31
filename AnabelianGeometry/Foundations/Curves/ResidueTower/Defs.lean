import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.ReducedTowerDefs

noncomputable section

namespace PadicSections
namespace G

open B

def layerResidueField {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
    {S : Fin n → HPlace k₁ L} (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    [Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))]
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) : IntermediateField (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
  IntermediateField.adjoin (IsLocalRing.ResidueField (towerRingComapBase W)) {z | ∃ a : W, (a : twT k₁ L A l (Set.range S)) ∈ N ∧ grdOneRed W a = z}

end G
end PadicSections
