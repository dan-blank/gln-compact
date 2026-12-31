import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def ClosedRk1 (E : Type u) [Field E] (O : ValuationSubring E) : Prop :=
  IsAlgClosed E ∧ CharZero E ∧ O ≠ ⊤ ∧ IsAlgClosed (IsLocalRing.ResidueField O) ∧
    ∀ x : O, x ≠ 0 → ∀ y ∈ IsLocalRing.maximalIdeal O, ∃ n : ℕ, y ^ n ∈ Ideal.span {x}

def Api_RedPlace5 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ G : GoodRed E O F Fb, G.NoDefect → G.DegreeOnePlaceReductionUnique


def Api_RedUnit5 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (f : F) (D : HDiv E F), f ∈ G.A → G.A.valuation f = 1 → IsDivOf E F f D →
    (∀ V ∈ D.support, V.deg = 1) →
    IsDivOf (IsLocalRing.ResidueField O) Fb (G.red f) (G.redDiv2 h D)


def ReductionKeepsPrincipalRankOne : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique),
    AllDegOne E F → ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb


def Api_LiftL5 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (D : HDiv E F), (∀ V ∈ D.support, V.deg = 1) →
    (∀ f ∈ LSp D, f ∈ G.A → G.red f ∈ LSp (G.redDiv2 h D)) ∧
    (Module.finrank E (LSp D) = Module.finrank (IsLocalRing.ResidueField O) (LSp (G.redDiv2 h D)) →
      ∀ fb ∈ LSp (G.redDiv2 h D), ∃ f ∈ LSp D, f ∈ G.A ∧ G.red f = fb)


end V
end PadicSections
