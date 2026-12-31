import AnabelianGeometry.Foundations.Algebra.PsiTorsion.FrobeniusStability

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ThetaStableTorsionSubmodule

open FrobeniusLevelData NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan

variable {X : FrobeniusLevelData}

section
variable (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) {La : Finset X.A}
  {S : X.A} (hC : IsIntegralLiftChoice X La S)
include hX hC

theorem S_mul_mem_Om {a : X.A} (ha : a ∈ ThetaIterateSpan X n0 x0 D La) : S * a ∈ ThetaIterateSpan X n0 x0 D La :=
  mul_mem_theta_image_of_frobenius_stable hX n0 x0 D hC (si_iterate_S_mem_R0 hX hC) ha

theorem S_pow_mul_mem_Om (n : ℕ) {a : X.A} (ha : a ∈ ThetaIterateSpan X n0 x0 D La) : S ^ n * a ∈ ThetaIterateSpan X n0 x0 D La := by
  induction n with
  | zero => simpa using ha
  | succ n ih => rw [pow_succ', mul_assoc]; exact S_mul_mem_Om hX n0 x0 D hC ih

def TT : Submodule X.Wk X.A where
  carrier := {a | ∃ j : ℕ, S ^ j * a ∈ ThetaIterateSpan X n0 x0 D La}
  add_mem' := by
    rintro a b ⟨j, hj⟩ ⟨j', hj'⟩
    refine ⟨j + j', ?_⟩
    have e : S ^ (j + j') * (a + b) = S ^ j' * (S ^ j * a) + S ^ j * (S ^ j' * b) := by ring
    rw [e]
    exact add_mem (S_pow_mul_mem_Om hX n0 x0 D hC j' hj) (S_pow_mul_mem_Om hX n0 x0 D hC j hj')
  zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem _⟩
  smul_mem' := by
    rintro c a ⟨j, hj⟩
    exact ⟨j, by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hj⟩

end

end ThetaStableTorsionSubmodule
end Hzk
end G
end PadicSections
