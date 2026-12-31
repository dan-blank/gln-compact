import ForMathlib.CommutativeAlgebra.Generators
import ForMathlib.Valuation.Basic
import ForMathlib.Valuation.Discrete.Basic
later_mathlib

namespace FunctionField

open WithZero

variable {K : Type*} [Field K]

open Classical in
noncomputable def _root_.ValuationSubring.discreteValuation (O : ValuationSubring K) :
    Valuation K ℤᵐ⁰ :=
  if _ : IsDiscreteValuationRing O then (IsDiscreteValuationRing.maximalIdeal O).valuation K else 1

noncomputable def ord (O : ValuationSubring K) (f : K) : ℤ := O.discreteValuation.ord f

def OrdGE (O : ValuationSubring K) (e : ℤ) (f : K) : Prop := O.discreteValuation f ≤ exp (-e)

variable {O : ValuationSubring K} {e e' : ℤ} {f g π : K}

variable (O) in
theorem _root_.ValuationSubring.isEquiv_discreteValuation [IsDiscreteValuationRing O] :
    O.discreteValuation.IsEquiv O.valuation := by
  rw [ValuationSubring.discreteValuation, dif_pos ‹_›]
  exact IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv O

theorem ordGE_zero_iff [IsDiscreteValuationRing O] : OrdGE O 0 f ↔ f ∈ O :=
  O.isEquiv_discreteValuation.le_one_iff_le_one.trans (O.valuation_le_one_iff f)

theorem OrdGE.mono (h : OrdGE O e f) (le : e' ≤ e) : OrdGE O e' f :=
  h.trans (exp_le_exp.2 (neg_le_neg le))

theorem OrdGE.mul (hf : OrdGE O e f) (hg : OrdGE O e' g) : OrdGE O (e + e') (f * g) := by
  simpa only [OrdGE, map_mul, neg_add, exp_add] using mul_le_mul' hf hg

theorem OrdGE.pow (hf : OrdGE O e f) (j : ℕ) : OrdGE O (j * e) (f ^ j) := by
  simpa [OrdGE, ← exp_nsmul] using pow_le_pow_left' hf j

theorem ord_div (hf : f ≠ 0) (hg : g ≠ 0) : ord O (f / g) = ord O f - ord O g :=
  Valuation.ord_div _ hf hg

theorem ord_prod {ι : Type*} {s : Finset ι} {f : ι → K} (ne : ∀ i ∈ s, f i ≠ 0) :
    ord O (∏ i ∈ s, f i) = ∑ i ∈ s, ord O (f i) :=
  Valuation.ord_prod _ ne

theorem ord_pow (f : K) (j : ℕ) : ord O (f ^ j) = j * ord O f := Valuation.ord_pow _ f j

variable [IsDiscreteValuationRing O]

theorem exists_pow_mul_mem (hg : O.valuation g < 1) (f : K) : ∃ N : ℕ, g ^ N * f ∈ O := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  obtain ⟨N, lt : O.discreteValuation g ^ N < (O.discreteValuation f)⁻¹⟩ :=
    exists_pow_lt₀ (O.isEquiv_discreteValuation.lt_one_iff_lt_one.2 hg)
      (.mk0 _ (O.discreteValuation.ne_zero_iff.2 ne))⁻¹
  refine ⟨N, ordGE_zero_iff.1 ?_⟩
  simpa [OrdGE, ne] using mul_le_mul_left lt.le (O.discreteValuation f)

end FunctionField
