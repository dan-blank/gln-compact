import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def GoodRed.NoDefect {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F]
    [Algebra E F] {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) : Prop :=
  ∃ x : F, x ∈ G.A ∧ Transcendental (IsLocalRing.ResidueField O) (G.red x) ∧
    0 < Module.finrank (IntermediateField.adjoin E ({x} : Set F)) F ∧
    Module.finrank (IntermediateField.adjoin E ({x} : Set F)) F =
      Module.finrank
        (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb)) Fb

def Api_RedDiv02 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique), AllDegOne E F →
    ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb

end V
end PadicSections
