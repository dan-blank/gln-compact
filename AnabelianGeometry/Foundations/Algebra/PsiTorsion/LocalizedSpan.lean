import AnabelianGeometry.Foundations.Algebra.PsiTorsion.ClearingDenominators

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace LocalizedSubring

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan FrobeniusIterateAeval

variable {X : FrobeniusLevelData} {La : Finset X.A} {S : X.A}

def LocalizedAwaySubring (hC : IsIntegralLiftChoice X La S) : Subring X.A where
  carrier := {a | ∃ i : ℕ, S ^ i * a ∈ R0 X La}
  mul_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem' hC hi hj⟩
  one_mem' := ⟨0, by rw [pow_zero, mul_one]; exact one_mem hC⟩
  add_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    have e : S ^ (i + j) * (a + b) = S ^ j * (S ^ i * a) + S ^ i * (S ^ j * b) := by ring
    rw [e]
    exact add_mem (mul_mem' hC (pow_mem' hC (S_mem hC) _) hi)
      (mul_mem' hC (pow_mem' hC (S_mem hC) _) hj)
  zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem _⟩
  neg_mem' := by
    rintro a ⟨i, hi⟩
    exact ⟨i, by rw [mul_neg]; exact neg_mem hi⟩

variable (hC : IsIntegralLiftChoice X La S)
include hC

theorem R0_le {a : X.A} (ha : a ∈ R0 X La) : a ∈ LocalizedAwaySubring hC := ⟨0, by rwa [pow_zero, one_mul]⟩

theorem aeval_R0 (P : Polynomial X.Wk) : aeval X.Dt.y P ∈ R0 X La := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | monomial n c =>
    rw [aeval_monomial, ← Algebra.smul_def]
    exact Submodule.smul_mem _ c (pow_mem' hC (y_mem hC) n)

theorem aeval_mem (P : Polynomial X.Wk) : aeval X.Dt.y P ∈ LocalizedAwaySubring hC := R0_le hC (aeval_R0 hC P)

end LocalizedSubring
end Hzk
end G
end PadicSections
