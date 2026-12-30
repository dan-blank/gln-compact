module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four.TraceDual
open NumberField Module MvPolynomial
open scoped Pointwise
open NumberField Module

theorem isIntegral_of_root {E : Type} [Field E] {n : ℕ} (x : E) (e : Fin n → E) (he : ∀ k, IsIntegral ℤ (e k))
    (h : x ^ n + ∑ k, e k * x ^ (k : ℕ) = 0) : IsIntegral ℤ x := by
  let A := integralClosure ℤ E
  let f : Fin n → A := fun k => ⟨e k, he k⟩
  have hm : (Polynomial.X ^ n + ∑ k, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).Monic :=
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt f)
  refine isIntegral_trans (R := ℤ) (A := A) x ⟨_, hm, ?_⟩
  simpa [Polynomial.eval₂_finsetSum, f] using h

open NumberField Module

open Module

open MvPolynomial

end AbcNumberFields.V.Four.TraceDual
