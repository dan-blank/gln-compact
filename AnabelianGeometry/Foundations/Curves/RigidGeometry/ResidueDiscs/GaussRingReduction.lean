import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

namespace PadicSections
namespace K
namespace GaussRingReduction₂

open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem genus_unique {K L : Type} [Field K] [Field L] [Algebra K L] {g1 g2 : ℤ}
    (h1 : IsGenus K L g1) (h2 : IsGenus K L g2) : g1 = g2 := by
  obtain ⟨D1, e1⟩ := h1.2
  obtain ⟨D2, e2⟩ := h2.2
  have a1 := (h2.1 D1).2
  have a2 := (h1.1 D2).2
  omega

end GaussRingReduction₂
end K
end PadicSections
