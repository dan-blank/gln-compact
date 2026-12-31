import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
namespace KosA

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def GlRel {n : ℕ} (E : Fin n → Fin n → Module.End ℂ V) : Prop :=
  ∀ k l m p, E k l * E m p - E m p * E k l = (if l = m then E k p else 0) - (if p = k then E m l else 0)

def IsIrreducibleHighestWeight {n : ℕ} (E : Fin n → Fin n → Module.End ℂ V) (lam : Fin n → ℤ) : Prop :=
  (∃ v : V, v ≠ 0 ∧ (∀ k, E k k v = (lam k : ℂ) • v) ∧ ∀ k l, k < l → E k l v = 0) ∧
  ∀ U : Submodule ℂ V, (∀ k l, ∀ u ∈ U, E k l u ∈ U) → U = ⊥ ∨ U = ⊤

def sgn {d : ℕ} (j : Fin d) (S : Finset (Fin d)) : ℤ := (-1) ^ (S.filter (· < j)).card

def ix {a b : ℕ} (x : Fin a) (y : Fin b) : Fin (a * b) := finProdFinEquiv (x, y)

def eps {d : ℕ} (j : Fin d) (φ : Finset (Fin d) → V) : Finset (Fin d) → V :=
  fun S => if j ∈ S then sgn j S • φ (S.erase j) else 0

def iota {d : ℕ} (j : Fin d) (φ : Finset (Fin d) → V) : Finset (Fin d) → V :=
  fun S => if j ∈ S then 0 else sgn j (insert j S) • φ (insert j S)

def dK {a b : ℕ} (E : Fin (a + b) → Fin (a + b) → Module.End ℂ V) :
    Module.End ℂ (Finset (Fin (a * b)) → V) :=
  LinearMap.pi fun S => ∑ j ∈ S, sgn j S •
    (E (Fin.castAdd b (finProdFinEquiv.symm j).1) (Fin.natAdd a (finProdFinEquiv.symm j).2) ∘ₗ
      LinearMap.proj (S.erase j))

def rs {n : ℕ} (μ : Fin n → ℤ) (k : Fin n) : ℤ := μ k + ((n - 1 - (k : ℕ) : ℕ) : ℤ)

end KosA

end ArtinAllFieldsProofs.P3_11
