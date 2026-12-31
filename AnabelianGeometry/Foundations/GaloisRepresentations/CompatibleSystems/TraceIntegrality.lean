import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.ElementsOfGivenNorm
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.VariablePrime

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleSystemConstruction

open Classical NumberField Finset Polynomial
open RealQuadraticModularity (Qb)

def cb (k : ℕ) : ℤ[X] := (Chebyshev.S ℤ k + Chebyshev.S ℤ ((k : ℤ) - 1)).comp (X - 2)

section
variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F}
def HasIntegralCoordinates₂ (γ : IntegralParamQuaternionAlgebra a b) : Prop := ∀ c, IsIntegral ℤ (co γ c)
def IsScalarQuaternion (γ : IntegralParamQuaternionAlgebra a b) : Prop := ∃ c : F, γ = algebraMap F _ c
def IsFiniteSchwartzFunction (φ : IntegralParamQuaternionAlgebra a b → ℂ) : Prop := ∃ m : ℕ, m ≠ 0 ∧ ∀ γ, (φ γ ≠ 0 → HasIntegralCoordinates₂ ((m : F) • γ)) ∧ ∀ δ, HasIntegralCoordinates₂ δ → φ (γ + (m : F) • δ) = φ γ
def pk (k : HilbertQuasimodularForms.T F → ℕ) (ν : F) : ℂ := ∏ τ : HilbertQuasimodularForms.T F, ((τ ν : ℝ) : ℂ) ^ k τ
def ch (k : HilbertQuasimodularForms.T F → ℕ) (γ : IntegralParamQuaternionAlgebra a b) : ℝ := ∏ τ : HilbertQuasimodularForms.T F, aeval (τ (4 * γ.re ^ 2 / nr γ)) (cb (k τ))
def HarmonicPolynomials (a b : 𝓞 F) (k : HilbertQuasimodularForms.T F → ℕ) : Submodule ℂ (IntegralParamQuaternionAlgebra a b → ℂ) := Submodule.span ℂ {P | ∃ ξ : HilbertQuasimodularForms.T F → Fin 4 → ℂ,
  (∀ τ : HilbertQuasimodularForms.T F, ((τ (a : F) * τ (b : F) : ℝ) : ℂ) * ξ τ 0 ^ 2 - ((τ (b : F) : ℝ) : ℂ) * ξ τ 1 ^ 2 - ((τ (a : F) : ℝ) : ℂ) * ξ τ 2 ^ 2 + ξ τ 3 ^ 2 = 0) ∧
    P = fun γ => ∏ τ : HilbertQuasimodularForms.T F, (∑ c, ξ τ c * ((τ (co γ c) : ℝ) : ℂ)) ^ (2 * k τ)}
def Tm {A : Type} [Ring A] {h : ℕ} (B : Ideal (𝓞 F) → Fin h → Fin h → Finset (IntegralParamQuaternionAlgebra a b)ˣ) (ρ : (IntegralParamQuaternionAlgebra a b)ˣ → A) (𝔫 : Ideal (𝓞 F)) : Matrix (Fin h) (Fin h) A :=
  fun i j => ∑ γ ∈ B 𝔫 i j, ρ γ
variable (l : ℕ) (St : Finset (Ideal (𝓞 F))) {h : ℕ} (B : Ideal (𝓞 F) → Fin h → Fin h → Finset (IntegralParamQuaternionAlgebra a b)ˣ)
def ListsSphereCarriers {V : Type} [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V] (d : V → V → Ideal (𝓞 F)) (x : Fin h → V) : Prop :=
  (∀ v : V, ∃! j, ∃ γ : (IntegralParamQuaternionAlgebra a b)ˣ, IsScalarCongruentOne l γ.1 ∧ v = γ • x j) ∧ ∀ 𝔫 i j, Set.InjOn (fun γ => γ • x j) (B 𝔫 i j : Set (IntegralParamQuaternionAlgebra a b)ˣ) ∧
    (∀ γ ∈ B 𝔫 i j, ∀ 𝔭 : FinitePrime₆ F, (l : 𝓞 F) ∈ 𝔭.asIdeal → CoordinatesOrderAtLeast 𝔭 (od 𝔭 (l : F)) (γ.1 - 1)) ∧
    ∀ γ : (IntegralParamQuaternionAlgebra a b)ˣ, IsScalarCongruentOne l γ.1 → ((∃ γ' ∈ B 𝔫 i j, γ' • x j = γ • x j) ↔ IsCoprime 𝔫 (Ideal.span {(l : 𝓞 F)}) ∧
      ∀ 𝔭 ∈ GoodPrimeSet l St, ∃ e, ct 𝔭 𝔫 = ct 𝔭 (d (x i) (γ • x j)) + 2 * e)
def B1 : Prop := h ≠ 0 ∧ (∀ 𝔫 i j, ∀ γ ∈ B 𝔫 i j, IsCoprime 𝔫 (Ideal.span {(l : 𝓞 F)}) ∧
    ∀ 𝔭 : FinitePrime₆ F, (l : 𝓞 F) ∈ 𝔭.asIdeal → CoordinatesOrderAtLeast 𝔭 (od 𝔭 (l : F)) (γ.1 - 1)) ∧
  (∀ 𝔭 i, IsGoodPrimeAway l St 𝔭 → ∑ j, #(B 𝔭 i j) = Ideal.absNorm 𝔭 + 1) ∧
  ∀ (A : Type) [Ring A] (ρ : (IntegralParamQuaternionAlgebra a b)ˣ →* A), (∀ γ, IsScalarQuaternion γ.1 → ρ γ = 1) → Tm B ρ ⊤ = 1 ∧ ∀ 𝔫,
    (∀ i j, Tm B ρ 𝔫 i j = ∑ γ ∈ B 𝔫 j i, ρ γ⁻¹) ∧ (∀ 𝔮 ∈ St, Tm B ρ (𝔮 * 𝔫) = Tm B ρ 𝔫) ∧ ∀ 𝔭, IsGoodPrimeAway l St 𝔭 →
      (¬ 𝔭 ∣ 𝔫 → Tm B ρ (𝔭 * 𝔫) = Tm B ρ 𝔭 * Tm B ρ 𝔫) ∧
      Tm B ρ 𝔭 * Tm B ρ (𝔭 * 𝔫) = Tm B ρ (𝔭 ^ 2 * 𝔫) + Ideal.absNorm 𝔭 • Tm B ρ 𝔫
def B2 : Prop := ∀ 𝔫 i, (∀ γ ∈ B 𝔫 i i, (∀ ν ∈ 𝔫, IsIntegral ℤ ((ν : F) * (4 * γ.1.re ^ 2 / nr γ.1))) ∧
    (IsScalarQuaternion γ.1 ∨ (1 : ℚ) ≤ Algebra.norm ℚ (1 - γ.1.re ^ 2 / nr γ.1) * Ideal.absNorm 𝔫)) ∧
  ((∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → 𝔭 ∣ 𝔫 → IsGoodPrimeAway l St 𝔭) → #{γ ∈ B 𝔫 i i | IsScalarQuaternion γ.1} = if IsSquare 𝔫 then 1 else 0)
def B3 : Prop := ∀ (𝔱 : Ideal (𝓞 F)) (i j : Fin h), 𝔱 ≠ ⊥ → ∃ (n : ℕ) (s : Fin n → F) (φ : Fin n → IntegralParamQuaternionAlgebra a b → ℂ),
  (∀ e, HilbertQuasimodularForms.IsTotallyPositiveElement (s e) ∧ IsFiniteSchwartzFunction (φ e) ∧ ∀ γ, φ e γ ≠ 0 → ∃ ν ∈ 𝔱, s e * nr γ = ν) ∧
  ∀ f : IntegralParamQuaternionAlgebra a b → ℂ, (∀ (c : F) γ, c ≠ 0 → f (c • γ) = f γ) → ∀ ν ∈ 𝔱, HilbertQuasimodularForms.Pos ν →
    ∑ e, ∑ᶠ γ ∈ {γ | s e * nr γ = ν}, φ e γ * f γ = ∑ γ ∈ B (Ideal.span {ν} / 𝔱) i j, f γ.1
def IsEigenvalueFamily₂ (k : HilbertQuasimodularForms.T F → ℕ) (y : Fin (h * dm k) → Ideal (𝓞 F) → Qb) : Prop :=
  (∀ i, SatisfiesHeckeRecursion l St (y i) ∧ (∀ 𝔫, ((y i 𝔫 : Qb) : ℂ).im = 0) ∧ ∃ P : Fin h → Fin h → IntegralParamQuaternionAlgebra a b → ℂ, (∀ s t, P s t ∈ HarmonicPolynomials a b k) ∧
    ∀ 𝔫, ((y i 𝔫 : Qb) : ℂ) = ∑ s, ∑ t, ∑ γ ∈ B 𝔫 s t, P s t γ.1 / pk k (nr γ.1)) ∧
  ∀ 𝔫, ∑ i, ((y i 𝔫 : Qb) : ℂ) = ∑ s, ∑ γ ∈ B 𝔫 s s, ((ch k γ.1 : ℝ) : ℂ)
end

def ForAllQuaternionUnitArrays (X : ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (l : ℕ) (St : Finset (Ideal (𝓞 F))) (h : ℕ), (Ideal (𝓞 F) → Fin h → Fin h → Finset (IntegralParamQuaternionAlgebra a b)ˣ) → Prop) : Prop :=
  ForAllQuaternionActions fun F _ _ a b l St V _ d => ∀ (h : ℕ) (B : Ideal (𝓞 F) → Fin h → Fin h → Finset (IntegralParamQuaternionAlgebra a b)ˣ) (x : Fin h → V), ListsSphereCarriers l St B d x → X F a b l St h B
def X1 : Prop := ForAllQuaternionUnitArrays fun F _ _ a b l St h B => B1 l St B
def X2 : Prop := ForAllQuaternionUnitArrays fun F _ _ a b l St h B => B2 l St B
def E1 (l : ℕ) [Fact l.Prime] : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (j : Qb →+* PadicAlgCl l) (St : Finset (Ideal (𝓞 F))) (h : ℕ) (B : Ideal (𝓞 F) → Fin h → Fin h → Finset (IntegralParamQuaternionAlgebra a b)ˣ) (k : HilbertQuasimodularForms.T F → ℕ),
  IsTotallyDefinite a b → B1 l St B → ∃ y, IsEigenvalueFamily₂ l St B k y ∧ dm k ≤ #{i | ∀ 𝔭, IsGoodPrimeAway l St 𝔭 →
    ‖j (y i 𝔭 - 1 - (Ideal.absNorm 𝔭 : Qb))‖ ^ h ≤ ‖(l : PadicAlgCl l)‖}
end CompatibleSystemConstruction
end G
end PadicSections
