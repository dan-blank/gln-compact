import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements

universe u

namespace PadicSections
namespace K

open B V

def RiemannRochSpaceFiniteDim : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ X : HDiv k F, FiniteDimensional k (LSp X)

def ExistsNonspecialDegreeGenusSubOne : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∃ (g : ℕ) (D : HDiv k F), IsGenus k F g ∧ LSp D = ⊥ ∧ D.deg + 1 = g

def ExistsDivisorDimAddEqDegree : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∃ D : HDiv k F, ∀ E : HDiv k F, 0 ≤ E →
    (Module.finrank k (LSp (D + E)) : ℤ) = E.deg

def FlagPreservingDeterminant : Prop := ∀ (k V W : Type u) [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] (n : ℕ)
  (Vs : ℕ → Submodule k V) (Ws : ℕ → Submodule k W) (c : ℕ → k) (T T' : V →ₗ[k] W),
  Vs 0 = ⊤ → Ws 0 = ⊤ → (∀ i < n, Vs (i + 1) ≤ Vs i ∧ Ws (i + 1) ≤ Ws i) →
  (∀ i < n, Module.finrank k (Vs i) = Module.finrank k (Vs (i + 1)) + 1 ∧
    Module.finrank k (Ws i) = Module.finrank k (Ws (i + 1)) + 1) →
  Module.finrank k (Vs n) = Module.finrank k (Ws n) →
  (∀ i ≤ n, ∀ x ∈ Vs i, T x ∈ Ws i ∧ T' x ∈ Ws i) →
  (∀ i < n, ∀ x ∈ Vs i, T x - c i • T' x ∈ Ws (i + 1)) →
  (∀ i < n, ∀ x ∈ Vs i, T' x ∈ Ws (i + 1) → x ∈ Vs (i + 1)) →
  (∀ x ∈ Vs n, T x = T' x) → (∀ x ∈ Vs n, T' x = 0 → x = 0) →
  ∃ e : V ≃ₗ[k] W, e.toLinearMap = T' ∧
    LinearMap.det (e.symm.toLinearMap ∘ₗ T) = ∏ i ∈ Finset.range n, c i

def DeterminantEqValueOnDivisor : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ (D Fd G Z : HDiv k F) (f γ : F) (z : k),
  (∀ E : HDiv k F, 0 ≤ E → (Module.finrank k (LSp (D + E)) : ℤ) = E.deg) →
  0 ≤ Fd → 0 ≤ G → 0 ≤ Z → InL Fd f → γ ≠ 0 → IsDivOf k F γ (Z - G) →
  (∀ V ∈ Z.support, Fd V = 0) → IsValueOnDivisor f Z z →
  ∀ T T' : (LSp (D + G) × LSp (D + Fd)) →ₗ[k] LSp (D + Fd + G),
  (∀ a b, ((T (a, b) : LSp (D + Fd + G)) : F) = f * (a : F) + γ * (b : F)) →
  (∀ a b, ((T' (a, b) : LSp (D + Fd + G)) : F) = (a : F) + γ * (b : F)) →
  ∃ e : (LSp (D + G) × LSp (D + Fd)) ≃ₗ[k] LSp (D + Fd + G), e.toLinearMap = T' ∧
    LinearMap.det (e.symm.toLinearMap ∘ₗ T) = z

end K
end PadicSections
