import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statement

noncomputable section

namespace PadicSections
namespace G

open B

section Vocab

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}

abbrev towerRingComapBase (W : ValuationSubring (twT k₁ L A l (Set.range S))) : ValuationSubring L :=
  W.comap (algebraMap L (twT k₁ L A l (Set.range S)))

def grdOneRed (W : ValuationSubring (twT k₁ L A l (Set.range S))) (a : W) : AlgebraicClosure (IsLocalRing.ResidueField W) :=
  algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))
    (IsLocalRing.residue W a)

end Vocab

end G
end PadicSections
