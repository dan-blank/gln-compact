import AbcConjecture.NumberFields.BinaryForm.NumberField.Assembly
import AbcConjecture.NumberFields.FieldSide.ApproximateUnit
import AbcConjecture.NumberFields.FieldSide.HouseCalculus

noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial NumberField Module AbcNumberFields.UniformInequality AbcNumberFields.F

namespace SizesBasic

theorem formEval_zero_one {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : formEval G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [formEval, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm hne
    have hdeg : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply hne
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

end SizesBasic

end AbcNumberFields.BinaryForm
