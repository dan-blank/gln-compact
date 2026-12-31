import Mathlib
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Matrix Polynomial
section
variable {k R : Type} [Field k] [Ring R] [Algebra k R]
def IsDer (f : R →ₗ[k] R) : Prop := ∀ x y, f (x * y) = f x * y + x * f y
def IsDerivationOfDegree (A : ℕ → Submodule k R) (n : ℕ) (f : R →ₗ[k] R) : Prop := IsDer f ∧ ∀ m : ℕ, ∀ x ∈ A m, f x ∈ A (m + n)
def DetectsDerivations (A : ℕ → Submodule k R) (s : ℕ) (X : Fin 4 → R) : Prop := (∀ a, X a ∈ A s) ∧ Function.Injective (FreeAlgebra.lift k X) ∧ Subalgebra.center k R = ⊥ ∧
  ∀ (n : ℕ) (f : Fin 4 → R →ₗ[k] R), (∀ a, IsDerivationOfDegree A n (f a)) → ∑ a, f a (X a) ∈ Algebra.adjoin k (Set.range X) → ∀ a,
    (n = 0 → ∃ c : k, ∀ m : ℕ, ∀ x ∈ A m, f a x = (c * (m : k)) • x) ∧ (1 ≤ n → ∃ b ∈ Algebra.adjoin k (Set.range X), ∀ x, f a x = b * x - x * b)
def IsBasisOrAlternatingTriple (u : Fin 4 → k) : Prop := (∃ i, u = Pi.single i 1) ∨ ∃ i j m : Fin 4, i < j ∧ j < m ∧ u = Pi.single i 1 - Pi.single j 1 + Pi.single m 1
def iu (u : Fin 4 → k) : FreeAlgebra k (Fin 4) := ∑ i, u i • FreeAlgebra.ι k i
def adjointLinearMap₃ (k : Type) [Field k] [Algebra k R] (b : R) : R →ₗ[k] R := LinearMap.mulLeft k b - LinearMap.mulRight k b
end
def IsGradedWithDegreeOperator {k R : Type} [Field k] [Ring R] [Algebra k R] (A : ℕ → Submodule k R) (hd : R →ₗ[k] R) : Prop := iSupIndep A ∧ iSup A = ⊤ ∧ 1 ∈ A 0 ∧ (1 : R) ≠ 0 ∧
  (∀ m n : ℕ, ∀ x ∈ A m, ∀ y ∈ A n, x * y ∈ A (m + n)) ∧ ∀ m : ℕ, ∀ x ∈ A m, hd x = (m : k) • x
end OuterAction₂
end G
end PadicSections
