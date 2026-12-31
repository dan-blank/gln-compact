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

theorem OrdGE.mono (h : OrdGE O e f) (le : e' ≤ e) : OrdGE O e' f :=
  h.trans (exp_le_exp.2 (neg_le_neg le))

theorem OrdGE.mul (hf : OrdGE O e f) (hg : OrdGE O e' g) : OrdGE O (e + e') (f * g) := by
  simpa only [OrdGE, map_mul, neg_add, exp_add] using mul_le_mul' hf hg

theorem OrdGE.pow (hf : OrdGE O e f) (j : ℕ) : OrdGE O (j * e) (f ^ j) := by
  simpa [OrdGE, ← exp_nsmul] using pow_le_pow_left' hf j

variable [IsDiscreteValuationRing O]

end FunctionField
