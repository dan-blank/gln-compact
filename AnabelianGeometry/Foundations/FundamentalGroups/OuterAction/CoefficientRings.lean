import AnabelianGeometry.Foundations.FundamentalGroups.OuterAction.DerivationNormalForm
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Polynomial
structure CoefficientRingDerivationData (l : ℕ) [Fact l.Prime] (O R R₀ : Type) [CommRing O] [Algebra ℤ_[l] O] [Ring R] [Algebra O R] [Ring R₀] [Algebra (ZMod l) R₀] where
  ϖ : O
  e : ℕ
  s : ℕ
  red : R →+* R₀
  A : ℕ → Submodule (ZMod l) R₀
  I : TwoSidedIdeal R
  h : R →ₗ[O] R
  hd : R₀ →ₗ[ZMod l] R₀
  Y : Fin 4 → R
  he : 1 ≤ e ∧ Associated (ϖ ^ e) (l : O) ∧ ∀ c : O, ∃ (n : ℤ) (c' : O), c = (n : O) + ϖ * c'
  cO : IsAdicComplete (Ideal.span {ϖ}) O
  cR : IsAdicComplete (Ideal.span {ϖ}) R
  tf : ∀ x : R, ϖ • x = 0 → x = 0
  hr : Function.Surjective red ∧ ∀ x, red x = 0 ↔ ∃ y : R, x = ϖ • y
  gr : IsGradedWithDegreeOperator A hd
  fg : ∃ S : Finset R₀, (∀ x ∈ S, x ∈ A 0 ∨ x ∈ A 1) ∧ Algebra.adjoin (ZMod l) (S : Set R₀) = ⊤
  hI : (∀ x : R, ϖ • x ∈ I → x ∈ I) ∧ (∀ x : R, (∀ n : ℕ, ∃ y ∈ I, ∃ z : R, x = y + ϖ ^ n • z) → x ∈ I) ∧ ∀ x, (∃ y ∈ I, red y = x) ↔ x ∈ ⨆ n : ℕ, A (n + 1)
  hh : (∀ x, red (h x) = hd (red x)) ∧ ∀ x, ∃ z : R, (h ^ l) x = h x + (l : O) • z
  hY : ¬ l ∣ s ∧ DetectsDerivations A s (red ∘ Y) ∧ ∀ a, Y a ∈ I ∧ ∃ z : R, h (Y a) = (s : O) • Y a + (l : O) ^ 2 • z
section
variable {l : ℕ} [Fact l.Prime] {O R R₀ : Type} [CommRing O] [Algebra ℤ_[l] O] [Ring R] [Algebra O R] [Ring R₀] [Algebra (ZMod l) R₀] (D : CoefficientRingDerivationData l O R R₀)
def CoefficientRingDerivationData.IsDivisibleByUniformizerPow₂ (n : ℕ) (f : R →ₗ[O] R) : Prop := ∀ x, ∃ y : R, f x = D.ϖ ^ n • y
def CoefficientRingDerivationData.GG (n : ℕ) (θ : R ≃ₐ[O] R) : Prop := (∀ x, θ x ∈ D.I ↔ x ∈ D.I) ∧ D.IsDivisibleByUniformizerPow₂ n (θ.toLinearMap - 1)
def CoefficientRingDerivationData.U (u : Fin 4 → ℤ) : R₀ := ∑ i, (u i : ZMod l) • D.red (D.Y i)
def CoefficientRingDerivationData.dd (a : ℤ) (u : Fin 4 → ℤ) : R₀ →ₗ[ZMod l] R₀ := (a : ZMod l) • D.hd + adjointLinearMap₃ (ZMod l) (D.U u)
end
end OuterAction₂
end G
end PadicSections
