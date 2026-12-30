module
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.BoundedExceptionalForm.Statements.CoefficientNorm

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit.Sized

open MvPolynomial

namespace BoundedProdOf

theorem coeffNorm_one {σ : Type} : coeffNorm (1 : MvPolynomial σ ℤ) = 1 := by
  unfold coeffNorm
  rw [support_one]
  simp

theorem bounded_one {σ : Type} : AbcNumberFields.V.EffectiveHeightInequalities.Bounded 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := (coeffNorm_one (σ := σ)).le
  simp only [coeffNorm] at h
  exact h

theorem bounded_mul (hM : CoeffNormMul) {σ : Type} {P Q : MvPolynomial σ ℤ} {g h : ℕ}
    (hP : AbcNumberFields.V.EffectiveHeightInequalities.Bounded g P) (hQ : AbcNumberFields.V.EffectiveHeightInequalities.Bounded h Q) :
    AbcNumberFields.V.EffectiveHeightInequalities.Bounded (g + h) (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have hPQ : coeffNorm (P * Q) ≤ coeffNorm P * coeffNorm Q := hM P Q
  have hP2 : coeffNorm P ≤ 2 ^ g := hP.2
  have hQ2 : coeffNorm Q ≤ 2 ^ h := hQ.2
  show coeffNorm (P * Q) ≤ 2 ^ (g + h)
  rw [pow_add]
  exact hPQ.trans (Nat.mul_le_mul hP2 hQ2)

end BoundedProdOf

end AbcNumberFields.LangStark.HallLangStarkExplicit.Sized
