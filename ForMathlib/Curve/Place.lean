import ForMathlib.CommutativeAlgebra.Localization.HomOn
import ForMathlib.Curve.FunctionField
later_mathlib

open IntermediateField Module Polynomial WithZero

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace Place

variable (P : Place k K)

variable {f g : K}

instance : P.1.IsTrivialOn k where
  eq_one := P.2.2

theorem ord_eq_neg_of_valuation_eq_exp {n : ℤ} (hf : P.1 f = exp n) : P.ord f = -n := by
  rw [ord, Valuation.ord, hf, log_exp]

theorem valuation_le_one_iff : P.1 f ≤ 1 ↔ 0 ≤ P.ord f := P.1.ord_nonneg_iff.symm

theorem valuation_lt_one_iff (hf : f ≠ 0) : P.1 f < 1 ↔ 0 < P.ord f := (P.1.ord_pos_iff hf).symm

theorem one_lt_valuation_iff : 1 < P.1 f ↔ P.ord f < 0 := by
  simpa only [not_le] using P.valuation_le_one_iff.not

theorem valuation_eq_one_iff (hf : f ≠ 0) : P.1 f = 1 ↔ P.ord f = 0 := (P.1.ord_eq_zero_iff hf).symm

@[simp] theorem ord_zero : P.ord 0 = 0 := P.1.ord_zero

@[simp] theorem ord_one : P.ord 1 = 0 := P.1.ord_one

@[simp] theorem ord_algebraMap (a : k) : P.ord (algebraMap k K a) = 0 := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · exact (P.valuation_eq_one_iff (by simpa)).mp (P.2.2 a ha)

@[simp] theorem ord_inv (f : K) : P.ord f⁻¹ = -P.ord f := P.1.ord_inv f

@[simp] theorem ord_pow (f : K) (n : ℕ) : P.ord (f ^ n) = n * P.ord f := P.1.ord_pow f n

@[simp] theorem ord_zpow (f : K) (n : ℤ) : P.ord (f ^ n) = n * P.ord f := P.1.ord_zpow f n

@[simp] theorem valuation_uniformizer : P.1 P.uniformizer = exp (-1) :=
  (P.2.1 (exp (-1))).choose_spec

@[simp] theorem ord_uniformizer : P.ord P.uniformizer = 1 :=
  P.ord_eq_neg_of_valuation_eq_exp P.valuation_uniformizer

theorem ord_eq_zero_of_isAlgebraic (hf : IsAlgebraic k f) : P.ord f = 0 := by
  obtain rfl | hf₀ := eq_or_ne f 0
  · exact P.ord_zero
  rw [← P.valuation_eq_one_iff hf₀]
  by_contra ne_one
  exact P.1.transcendental_of_ne_one k f hf₀ ne_one hf

theorem transcendental_of_ord_ne_zero (hf : P.ord f ≠ 0) : Transcendental k f :=
  mt P.ord_eq_zero_of_isAlgebraic hf

theorem valuation_le_exp_neg_one (hf : P.1 f < 1) : P.1 f ≤ exp (-1) :=
  (lt_mul_exp_iff_le exp_ne_zero).mp (by rwa [← exp_add, neg_add_cancel, exp_zero])

instance : P.1.IsNontrivial := ⟨P.uniformizer, by simp, by simp⟩

theorem ring_ne_top : P.ring ≠ ⊤ := P.1.valuationSubring_eq_top_iff.not_left.2 inferInstance

instance : IsDiscreteValuationRing P.ring := P.1.valuationSubring_isDiscreteValuationRing

theorem eq_of_ring_le {P Q : Place k K} (hPQ : P.ring ≤ Q.ring) : P = Q := by
  have equiv : P.1.IsEquiv Q.1 := (Valuation.isEquiv_iff_valuationSubring _ _).mpr
    (ValuationSubring.eq_of_le_of_ne_top P.ring hPQ Q.ring_ne_top)
  exact Subtype.ext (equiv.eq_of_ord_eq_one P.ord_uniformizer Q.ord_uniformizer)

@[simp] theorem mem_polesLE {P : Place k K} {n : ℤ} : f ∈ P.polesLE n ↔ P.1 f ≤ exp n := .rfl

theorem value_eq_of_valuation_sub_lt_one {a : k} (ha : P.1 (f - algebraMap k K a) < 1) :
    P.value f = a := by
  let π := (P.polesLE (-1)).mkQ
  have injective : (π ∘ₗ Algebra.linearMap k K).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun c zero ↦ ?_
    by_contra ne
    simp [π, P.2.2 c ne] at zero
  have same : π f = π (algebraMap k K a) :=
    (Submodule.Quotient.eq _).2 (P.valuation_le_exp_neg_one ha)
  rw [value, LinearMap.comp_apply, same]
  exact LinearMap.leftInverse_apply_of_inj injective a

@[simp] theorem value_algebraMap (a : k) : P.value (algebraMap k K a) = a :=
  P.value_eq_of_valuation_sub_lt_one (by simp)

variable (hP : P.deg = 1)
include hP

end Place

theorem mem_regularOn {S : Set (Place k K)} {f : K} : f ∈ regularOn k S ↔ ∀ P ∈ S, P.1 f ≤ 1 :=
  Iff.rfl

end Curve
