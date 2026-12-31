import Mathlib

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Filter Polynomial Finset
section
variable (p : ℕ) {K : Type}
section
variable [Field K]
def ph (x y ξ η : K) : K := (y + η) / (x - ξ)
def LiesOnCubicCurve (f : Cubic K) (x y : K) : Prop := f.a = 1 ∧ f.discr ≠ 0 ∧ y ^ 2 = f.toPoly.eval x
def tr (k : ℕ) (a : ℤ → K) : K := ∑ i ∈ range (p ^ k), a i
def TorsionTranslatesData (f : Cubic K) (ξ η ζ : ℕ → K) (c : ℕ) (x y z : ℤ → K) : Prop := (c : K) ≠ 0 ∧ f.b = -ξ 1 ∧ ξ (p ^ 2 - 1) = ξ 1 ∧ η (p ^ 2 - 1) = -η 1 ∧ tr p 2 z = c ∧ ∀ i, x (i + p ^ 2) = x i ∧ y (i + p ^ 2) = y i ∧ z (i + p ^ 2) = z i ∧
  LiesOnCubicCurve f (x i) (y i) ∧ ∀ (j : ℕ) φ, 0 < j → j < p ^ 2 → φ = ph (x i) (y i) (ξ j) (η j) → LiesOnCubicCurve f (ξ j) (η j) ∧ x i ≠ ξ j ∧ ∑ l ∈ range j, z (i + l) = φ + ζ j ∧ x (i + j) = φ ^ 2 - x i - ξ j - f.b ∧ y (i + j) = -y i - φ * (x (i + j) - x i)
def IsPolynomialOfDegreeLE₂ {I J : Type} (A : Set K) (g : I → J → K) (d : ℝ) (a : J → K) : Prop := ∃ G : MvPolynomial I K, (∀ m, G.coeff m ∈ A) ∧ G.totalDegree ≤ d ∧ ∀ j, a j = MvPolynomial.eval (g · j) G
def sh (z : ℤ → K) (l i : ℤ) : K := z (i + l)
def SumsOfProducts₂ {R : Type} [CommRing R] (G : Set R) (q : ℕ) : AddSubgroup R := .closure {a | ∃ g : Fin q → R, (∀ i, g i ∈ G) ∧ a = ∏ i, g i}
def GeneratorPowers {R : Type} [CommRing R] (n : ℕ) (M Γ Γ' : Set R) : Set R := {a | ∃ μ ∈ insert 1 M, a = μ ^ n ∨ (∃ γ ∈ Γ, a = γ ^ (n - 1) * μ) ∨ ∃ γ ∈ Γ', a = γ ^ (n / p)}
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
def NormedFieldAuxiliaryLemma : Prop := ∀ (K : Type) [Field K] (E C : Subfield K) f x y n (a u : Fin n → K), E ≤ C → LiesOnCubicCurve f x y → f.b ∈ E → f.c ∈ E → f.d ∈ E → Transcendental C x → LinearIndependent C u → (∀ i, a i ∈ C ∧ u i ∈ Subfield.closure (E ∪ {x, y})) →
  ∑ i, a i * u i ∈ Subfield.closure (E ∪ {x, y}) → ∀ i, a i ∈ E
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
section
variable (p : ℕ) {K : Type} [NontriviallyNormedField K] (z : ℕ → ℤ → K)
def HigherLevelCondition (la : K) : Prop := ∃ D : ℕ, ∀ s, (∃ a : ℤ, ∀ i, z s (i + p ^ (s + 2)) = z s i ∧ ∑ j ∈ range (p ^ s), z s (i + p ^ 2 * j) = z 0 i + a) ∧ IsPolynomialOfDegreeLE₂ (⊥ : Subring K) (sh (z s)) D fun _ => la ^ p ^ s
def IsNearTraceOfForm (n : ℕ) (Γ Γ' : Set (ℤ → K)) (q : ℕ) (a : K) (θ : ℝ) : Prop := ∀ᶠ s in atTop, ∀ᶠ J in atTop, ∃ Ψ ∈ SumsOfProducts₂ (GeneratorPowers p n (Set.range (sh (z s))) Γ Γ') (q * p ^ J), ‖tr p (s + 2) Ψ - a ^ p ^ J‖ ≤ θ ^ p ^ J
end
def WeightLemma : Prop := ForAllNormedFields fun p K _ π => ∀ (I : Type) [Finite I] (la : K) (z : ℕ → ℤ → K) (γ : I → ℤ → K) Γ Γ' (E : Subfield K) (c e k : ℕ), (la = π ∨ la = π⁻¹) → WeightZeroSubfieldCondition p π (fun t : Option I × ℤ => sh (t.1.elim (z 0) γ) t.2) E → (∀ l i, γ l (i + p ^ 2) = γ l i ∧ sh (γ l) i ∈ Γ') →
  (c : K) ≠ 0 → tr p 2 (z 0) = c → HigherLevelCondition p z la → e ≠ 0 → (∀ o μ (s m : ℕ), (fun _ => o) ∈ Γ → μ ^ p ^ s = la ^ m → IsNearTraceOfForm p z (p ^ e) Γ Γ' (p ^ k) (μ * o ^ ((p ^ e - 1) * p ^ k)) 0) ∧
  ∀ a (n q : ℕ) (μ : Fin n → K) (β : Fin n → ℤ → K) (θ θ' : ℝ), q < p ^ k → (fun _ => a) = ∑ t, μ t • β t → 0 < θ → (∀ t, μ t ∈ E ∧ β t ∈ SumsOfProducts₂ (GeneratorPowers p (p ^ e) (Set.range (sh (z 0))) Γ Γ') q ∧ ∀ i, ‖β t i‖ ≤ θ') →
    (la = π ∧ ∀ t, ‖μ t‖ < 1) ∨ (la = π⁻¹ ∧ θ' < θ) → IsNearTraceOfForm p z (p ^ e) Γ Γ' (p ^ k) a θ
end ProPGrothendieck.CurveTowers.U.V
