import Mathlib

open scoped commutatorElement

namespace PadicSections
namespace G

def cgLcs (X : Type) (k : ℕ) : Subgroup (FreeGroup X) :=
  (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k

def cgRel (X : Type) (k n : ℕ) : Subgroup (FreeGroup X) :=
  cgLcs X (k + 1) ⊔
    Subgroup.normalClosure {w | ∃ v ∈ cgLcs X k, w = v ^ n}

instance cgLcs_normal (X : Type) (k : ℕ) : (cgLcs X k).Normal := by
  unfold cgLcs; infer_instance

instance cgRel_normal (X : Type) (k n : ℕ) : (cgRel X k n).Normal := by
  unfold cgRel; infer_instance

theorem cgRel_comm (X : Type) (k n : ℕ) (a b : FreeGroup X) (ha : a ∈ cgLcs X k)
    (_hb : b ∈ cgLcs X k) : ⁅a, b⁆ ∈ cgRel X k n := by
  refine Subgroup.mem_sup_left ?_
  show ⁅a, b⁆ ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)
  rw [Subgroup.lowerCentralSeries_succ]
  exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top b)

abbrev FreeLcsGradedMul (X : Type) (k n : ℕ) : Type :=
  cgLcs X k ⧸ (cgRel X k n).subgroupOf (cgLcs X k)

instance (X : Type) (k n : ℕ) : CommGroup (FreeLcsGradedMul X k n) :=
  { (inferInstance : Group (FreeLcsGradedMul X k n)) with
    mul_comm := by
      intro a b
      induction a using QuotientGroup.induction_on with
      | H a =>
      induction b using QuotientGroup.induction_on with
      | H b =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      show ((a * b)⁻¹ * (b * a) : FreeGroup X) ∈ cgRel X k n
      have h := cgRel_comm X k n b⁻¹ a⁻¹ (inv_mem b.2) (inv_mem a.2)
      have e : ((a * b)⁻¹ * (b * a) : FreeGroup X) = ⁅(b : FreeGroup X)⁻¹, (a : FreeGroup X)⁻¹⁆ := by
        simp [commutatorElement_def, mul_assoc, mul_inv_rev]
      rw [e]; exact h }

end G
end PadicSections
