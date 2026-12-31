import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Curves.DivisorLifting.PlaceLifting
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def PrincipalReductionClassLifting : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    IsClosedEquicharRankOneValuedField E O → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (l : ℕ), l.Prime → (l : IsLocalRing.ResidueField O) ≠ 0 →
    ∀ D : HDiv E F, D ∈ DegreeZeroDivisors E F → G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb →
      ∃ E2 : HDiv E F, D - l • E2 ∈ Prin E F ∧
        G.redDiv2 h E2 ∈ Prin (IsLocalRing.ResidueField O) Fb

end G
end PadicSections
