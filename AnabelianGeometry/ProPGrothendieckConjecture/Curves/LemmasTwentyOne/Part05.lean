import Mathlib

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Filter Polynomial Finset
section
variable (p : ℕ) {K : Type}
section
variable [Field K]
def LiesOnCubicCurve (f : Cubic K) (x y : K) : Prop := f.a = 1 ∧ f.discr ≠ 0 ∧ y ^ 2 = f.toPoly.eval x
def IsPolynomialOfDegreeLE₂ {I J : Type} (A : Set K) (g : I → J → K) (d : ℝ) (a : J → K) : Prop := ∃ G : MvPolynomial I K, (∀ m, G.coeff m ∈ A) ∧ G.totalDegree ≤ d ∧ ∀ j, a j = MvPolynomial.eval (g · j) G
end
variable [NontriviallyNormedField K]
def SubfieldClosureCondition (E : Subfield K) : Prop := IsClosed (E : Set K) ∧ ∀ a, a ^ p ∈ E → a ∈ E
def AuxiliarySubfieldHull (A : Set K) : Subfield K := sInf {E | A ⊆ E ∧ SubfieldClosureCondition p E}
def WeightZeroConstants {I J : Type} (π : K) (g : I → J → K) : Set K := {μ | ∀ ε > (0 : ℝ), ∃ (n : ℕ) (a : J → K), IsPolynomialOfDegreeLE₂ {c | ∃ s, c ^ p ^ s ∈ Subring.closure {π}} g (ε * p ^ n) a ∧ ∀ j, ‖μ ^ p ^ n - a j‖ ≤ ε ^ p ^ n}
def WeightZeroSubfieldCondition {I J : Type} (π : K) (g : I → J → K) (E : Subfield K) : Prop := SubfieldClosureCondition p E ∧ π ∈ E ∧ ∀ μ ∈ E, ‖μ‖ < 1 → μ ∈ WeightZeroConstants p π g
end
def ForAllNormedFields (T : ∀ (_ : ℕ) (K : Type) [NontriviallyNormedField K], K → Prop) : Prop := ∀ (p : ℕ) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K p] (π : K),
  p.Prime → p ≠ 2 → π ≠ 0 → ‖π‖ < 1 → T p K π
def ForAllNormedFieldFamilies (T : ∀ (_ : ℕ) (K : Type) [NontriviallyNormedField K] (_ : K) (I J : Type), (I → J → K) → Prop) : Prop := ForAllNormedFields fun p K _ π => ∀ I J (g : I → J → K), (∃ C, ∀ i j, ‖g i j‖ ≤ C) → T p K π I J g
def T1 : Prop := ForAllNormedFieldFamilies fun p K _ π _ _ g => (∃ A : Subring K, (A : Set K) = WeightZeroConstants p π g) ∧ IsClosed (WeightZeroConstants p π g) ∧ (∀ a, a ^ p ∈ WeightZeroConstants p π g → a ∈ WeightZeroConstants p π g) ∧ WeightZeroSubfieldCondition p π g (AuxiliarySubfieldHull p {π})
structure CubicLevelConstants (K : Type) (r : ℕ) where
  (f f₀ : Cubic K)
  (ξ η ζ U W B : ℕ → K)
  c : ℕ
  (u w b u₀ w₀ b₀ : Fin r → K)
section
variable {K : Type} {r : ℕ} (d : CubicLevelConstants K r) (p : ℕ)
variable [NontriviallyNormedField K] (π : K)
def CubicLevelConstants.E : Subfield K := AuxiliarySubfieldHull p ({π, d.η 1, d.ζ 1, d.f.b, d.f.c, d.f.d} ∪ Set.range d.u ∪ Set.range d.w ∪ Set.range d.b)
end
end ProPGrothendieck.CurveTowers.U.V
