import ForMathlib.Field.LinearDisjointness.RegularExtension
import ForMathlib.Valuation.Discrete.Basic

open IntermediateField Module WithZero
open scoped TensorProduct

noncomputable section

namespace Curve

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

structure IsSeparating (t : K) : Prop where
  transcendental : Transcendental k t
  finite : FiniteDimensional k⟮t⟯ K
  separable : Algebra.IsSeparable k⟮t⟯ K

variable (K) in
class IsFunctionField : Prop where
  exists_isSeparating : ∃ t : K, IsSeparating k t

variable (K) in
def Place := {v : Valuation K ℤᵐ⁰ //
  Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k K a) = 1}

namespace Place

variable {k} (P : Place k K)

def ord (f : K) : ℤ := P.1.ord f

def ring : ValuationSubring K := P.1.valuationSubring

theorem algebraMap_mem_ring (a : k) : algebraMap k K a ∈ P.ring := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · obtain ⟨-, trivial_on_constants⟩ := P.2
    exact (trivial_on_constants a ha).le

instance : Algebra k P.ring :=
  ((algebraMap k K).codRestrict P.ring P.algebraMap_mem_ring).toAlgebra

instance : IsScalarTower k P.ring K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

abbrev ResidueField : Type _ := IsLocalRing.ResidueField P.ring

def deg : ℕ := finrank k P.ResidueField

def uniformizer : K := (P.2.1 (exp (-1))).choose

def polesLE (n : ℤ) : Submodule k K where
  carrier := {f | P.1 f ≤ exp n}
  add_mem' := P.1.map_add_le
  zero_mem' := by simp
  smul_mem' a f hf := by
    rw [Set.mem_ofPred, Algebra.smul_def, map_mul]
    exact mul_le_of_le_one_of_le (P.algebraMap_mem_ring a) hf

def value : K →ₗ[k] k :=
  ((P.polesLE (-1)).mkQ ∘ₗ Algebra.linearMap k K).leftInverse ∘ₗ (P.polesLE (-1)).mkQ

end Place

def regularOn (S : Set (Place k K)) : Subalgebra k K where
  carrier := {f | ∀ P ∈ S, P.1 f ≤ 1}
  mul_mem' hf hg P hP := P.ring.mul_mem _ _ (hf P hP) (hg P hP)
  add_mem' hf hg P hP := P.1.map_add_le (hf P hP) (hg P hP)
  algebraMap_mem' a P _ := P.algebraMap_mem_ring a

def finitePlaces (t : K) : Set (Place k K) := {P | P.1 t ≤ 1}

variable (K) in
abbrev Divisor := Place k K →₀ ℤ

namespace Divisor

variable {k}

def deg : Divisor k K →+ ℤ := Finsupp.liftAddHom fun P ↦ AddMonoidHom.mulRight (P.deg : ℤ)

def sections (D : Divisor k K) : Submodule k K where
  carrier := {f | ∀ P : Place k K, P.1 f ≤ exp (D P)}
  add_mem' hf hg P := P.1.map_add_le (hf P) (hg P)
  zero_mem' P := by simp
  smul_mem' a _ hf P := (P.polesLE (D P)).smul_mem a (hf P)

end Divisor

def div (f : K) : Divisor k K := ∑ᶠ P, .single P (P.ord f)

end Curve
