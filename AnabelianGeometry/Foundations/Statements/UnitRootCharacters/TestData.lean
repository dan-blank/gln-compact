import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.LocalIdeles
import AnabelianGeometry.Foundations.Statements.Places.Basic

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

structure UnitRootTestData (ka K k : Type) [Field ka] [Field K] [Algebra ka K] [Field k] where
  (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka) (pi : B.HPlace ka K → Kˣ) (Z : Finset (B.HPlace ka K)) (z a₀ : B.HPlace ka K)
  (θ : K →+* HahnSeries ℚ k) (δ m : ℕ) (e : Fin m → K) (χ : Ide ka K →* kˣ)
section
variable {ka K k : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k] (T : UnitRootTestData ka K k) {R : Type} [CommRing R] [Algebra k R]
def UnitRootTestData.s : ℕ := T.δ * (Nat.card ka - 1) - 1
def UnitRootTestData.NormOnePlusAtPlace (γ : Fin T.m → R) (x : B.HPlace ka K) : R := ∏ᶠ (σ : x.1 →+* k) (_ : IsLocalHom σ ∧ ∀ c, σ ⟨algebraMap ka K c, x.2.1 c⟩ = algebraMap ka k c),
  (1 + ∑ i, (if h : T.e i ∈ x.1 then σ ⟨T.e i, h⟩ else 0) • γ i)
def UnitRootTestData.Tau (n : ℕ) (τ : Polynomial (MvPolynomial (Fin T.m) k)) : Prop := ∃ L : List (MvPolynomial (Fin T.m) k), L.length ≤ n ∧ τ = (L.map fun a => 1 - Polynomial.C a * Polynomial.X).prod ∧
  ∀ a ∈ L, (∃ c : k, ∃ x ∈ T.Z.erase T.z, a = c • T.NormOnePlusAtPlace MvPolynomial.X x) ∨ ∃ (c : k) (lam : K →ₗ[ka] ka), (∀ w ∈ B.LSp (Finsupp.single T.a₀ (T.s - 1 : ℤ)), lam w = 0) ∧
    a = ∑ i, (c * algebraMap ka k (lam (T.e i))) • MvPolynomial.X i
end
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
