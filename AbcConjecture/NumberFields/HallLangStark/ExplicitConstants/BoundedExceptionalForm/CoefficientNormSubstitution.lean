module
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.BoundedExceptionalForm.Statements.CoefficientNorm

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit.Sized

open MvPolynomial

namespace CoeffNormBindOf

theorem coeffNorm_zero {σ : Type} : coeffNorm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coeffNorm]

theorem coeffNorm_sum_le (hA : CoeffNormAdd) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hA _ _).trans (Nat.add_le_add_left ih _)

end CoeffNormBindOf

end AbcNumberFields.LangStark.HallLangStarkExplicit.Sized
