import ForMathlib.Valuation.Polynomial.Basic

namespace ValuationSubring

variable {k K : Type*} [CommSemiring k] [Field K] [Algebra k K] {O : ValuationSubring K}

abbrev IsOver (O : ValuationSubring K) (k : Type*) [CommSemiring k] [Algebra k K] : Prop :=
  ∀ a : k, algebraMap k K a ∈ O

def IsOver.toSubalgebra (hO : O.IsOver k) : Subalgebra k K := { O with algebraMap_mem' := hO }

theorem IsOver.comap (hO : O.IsOver k) (F : Type*) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] : (O.comap (algebraMap F K)).IsOver k := fun a => by
  simpa [← IsScalarTower.algebraMap_apply] using hO a

theorem IsOver.trans {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
    {V : ValuationSubring F} (hV : V.IsOver k) (hO : O.IsOver V) : O.IsOver k := fun a =>
  IsScalarTower.algebraMap_apply k F K a ▸ hO ⟨_, hV a⟩

theorem div_mem_of_valuation_le (O : ValuationSubring K) {a b : K}
    (le : O.valuation a ≤ O.valuation b) : a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ le zero_le

end ValuationSubring

namespace FunctionField

open MvPolynomial

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

def localAt {R : Type*} [CommRing R] [Algebra R K] (A : Subalgebra R K) (O : ValuationSubring K) :
    Subalgebra R K where
  carrier := {x | ∃ s ∈ A, O.valuation s = 1 ∧ s * x ∈ A}
  mul_mem' := by
    rintro x y ⟨s, hs, hs', hx⟩ ⟨t, ht, ht', hy⟩
    exact ⟨s * t, mul_mem hs ht, by simp [hs', ht'], by
      simpa only [mul_mul_mul_comm s t] using mul_mem hx hy⟩
  add_mem' := by
    rintro x y ⟨s, hs, hs', hx⟩ ⟨t, ht, ht', hy⟩
    refine ⟨s * t, mul_mem hs ht, by simp [hs', ht'], ?_⟩
    convert add_mem (mul_mem ht hx) (mul_mem hs hy) using 1
    ring
  algebraMap_mem' a := ⟨1, one_mem A, map_one _, by simp⟩

def chart (k : Type*) [CommRing k] [Algebra k K] {ι : Type*} (x : ι → K) (b : ι) :
    Subalgebra k K :=
  Algebra.adjoin k (Set.range fun i => x i / x b)

variable {k}

structure Dominates {k : Type*} [CommRing k] [Algebra k K] (O : ValuationSubring K)
    (R : Subalgebra k K) : Prop where
  subset : (R : Set K) ⊆ O
  inv_mem : ∀ a ∈ R, O.valuation a = 1 → a⁻¹ ∈ R

def normalization {k : Type*} [CommRing k] [Algebra k K] (A : Subalgebra k K) : Subalgebra k K :=
  (integralClosure A K).restrictScalars k

end FunctionField
