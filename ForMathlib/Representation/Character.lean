import ForMathlib.Compatibility02.Zeta
later_mathlib

open Module
open scoped BigOperators Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G)

open Classical in
noncomputable def inducedClassFun (φ : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then φ ⟨_, h⟩ else 0

@[simp] theorem inducedClassFun_conj (φ : H → ℂ) (g x : G) :
    H.inducedClassFun φ (x * g * x⁻¹) = H.inducedClassFun φ g := by
  classical
  exact congrArg (HMul.hMul _) (Fintype.sum_equiv (.mulLeft x⁻¹) _ _ fun y => by simp [mul_assoc])

theorem expect_inducedClassFun_mul [Fintype H] (φ : H → ℂ) {θ : G → ℂ}
    (hθ : ∀ g x, θ (x * g * x⁻¹) = θ g) :
    𝔼 g, H.inducedClassFun φ g * θ g = 𝔼 h : H, φ h * θ h := by
  classical
  have sum_conj (x : G) :
      ∑ g, (if h : x⁻¹ * g * x ∈ H then φ ⟨_, h⟩ else 0) * θ g = ∑ h : H, φ h * θ h := by
    refine (Fintype.sum_of_injective (fun h : H => x * h * x⁻¹) (fun _ _ => by simp) _ _
      (fun g hg => ?_) fun h => ?_).symm
    · rw [dif_neg fun mem => hg ⟨⟨_, mem⟩, by group⟩, zero_mul]
    · simp [hθ, ← mul_assoc]
  simp only [Fintype.expect_eq_sum_div_card, inducedClassFun, mul_assoc (Nat.card H : ℂ)⁻¹,
    ← Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => sum_conj x]
  simp [field]

theorem expect_inducedClassFun [Fintype H] (φ : H → ℂ) : 𝔼 g, H.inducedClassFun φ g = 𝔼 h, φ h := by
  simpa using H.expect_inducedClassFun_mul φ (θ := 1) fun _ _ => rfl

end Subgroup
