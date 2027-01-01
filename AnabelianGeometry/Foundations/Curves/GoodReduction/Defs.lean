import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def IsClosedEquicharRankOneValuedField (E : Type) [Field E] (O : ValuationSubring E) : Prop :=
  IsAlgClosed E ∧ O ≠ ⊤ ∧ IsAlgClosed (IsLocalRing.ResidueField O) ∧
    (∀ x : O, x ≠ 0 → ∀ y ∈ IsLocalRing.maximalIdeal O, ∃ n : ℕ, y ^ n ∈ Ideal.span {x}) ∧
    ringChar E = ringChar (IsLocalRing.ResidueField O)

structure GoodReductionWithPlaces (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)) where
  Gr : GoodRed E O F Fb
  nd : Gr.NoDefect
  h : Gr.DegreeOnePlaceReductionUnique
  hd : ∀ D ∈ DegreeZeroDivisors E F, Gr.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb
  hp : ∀ D ∈ Prin E F, Gr.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb
  fin : S.Finite
  inj : ∀ P ∈ S, ∀ Q ∈ S, ∀ W : HPlace (IsLocalRing.ResidueField O) Fb,
    Gr.RedAt P W → Gr.RedAt Q W → P = Q

def IsDivisorDivisibleOff {K F : Type} [Field K] [Field F] [Algebra K F] (S : Set (HPlace K F)) (n : ℕ) (f : F) :
    Prop :=
  f ≠ 0 ∧ ∃ D : HDiv K F, IsDivOf K F f D ∧ ∀ P, P ∉ S → (n : ℤ) ∣ D P

def MultivariateHenselLemma : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E), IsClosedEquicharRankOneValuedField E O →
    ∀ (n : ℕ) (P : Fin n → MvPolynomial (Fin n) O) (a : Fin n → O),
      (∀ i, IsLocalRing.residue O (MvPolynomial.eval a (P i)) = 0) →
      IsUnit (IsLocalRing.residue O (Matrix.det
        (Matrix.of fun i j => MvPolynomial.eval a (MvPolynomial.pderiv j (P i))))) →
      ∃ b : Fin n → O, (∀ i, MvPolynomial.eval b (P i) = 0) ∧
        ∀ i, IsLocalRing.residue O (b i) = IsLocalRing.residue O (a i)

end G
end PadicSections
