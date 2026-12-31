import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def GoodRed.NoDefectBy {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F]
    [Algebra E F] {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (x : F) : Prop :=
  x ∈ G.A ∧ Transcendental (IsLocalRing.ResidueField O) (G.red x) ∧
    0 < Module.finrank (IntermediateField.adjoin E ({x} : Set F)) F ∧
    Module.finrank (IntermediateField.adjoin E ({x} : Set F)) F =
      Module.finrank
        (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb)) Fb

theorem noDefect_of_by {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u}
    [Field F] [Algebra E F] {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) {x : F} (h : G.NoDefectBy x) : G.NoDefect :=
  ⟨x, h⟩

end V
end PadicSections
