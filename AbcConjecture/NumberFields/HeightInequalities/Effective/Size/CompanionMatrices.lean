module
public import AbcConjecture.NumberFields.HeightInequalities.Effective.Size.SumsProductsStatement
import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.PolynomialSize

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Size
open MvPolynomial

namespace AddMulMatrices

theorem bounded_add {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g)) (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm_add_le P Q
  have h' : AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm P + AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm
    omega
  exact h.trans h'

theorem bounded_mul {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm_mul_le P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

theorem bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_one {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

end AddMulMatrices

end AbcNumberFields.V.EffectiveHeightInequalities.Size
