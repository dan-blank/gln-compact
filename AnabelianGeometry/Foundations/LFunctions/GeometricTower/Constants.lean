import Mathlib
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Tower
import AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField

noncomputable section

namespace PadicSections
namespace G
namespace GeometricTowerConstants

open B

private theorem powIter {M : Type} [Monoid M] (x : M) (p n : ℕ) (h : x ^ (p ^ n) = x) :
    ∀ m : ℕ, x ^ (p ^ (n * m)) = x := by
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem setEq (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    (hp : p.Prime) :
    HE.kSet (K := K) p = constSet ka (AlgebraicClosure K) := by
  haveI := Fact.mk hp
  letI := Fintype.ofFinite ka
  obtain ⟨f, -, hf⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (f : ℕ) := by rw [Nat.card_eq_fintype_card, hf]
  have hf1 : 1 ≤ (f : ℕ) := f.2
  ext x
  constructor
  · rintro ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    rw [hq, ← pow_mul, mul_comm]
    exact powIter x p n hx f
  · rintro ⟨n, hn, hx⟩
    refine ⟨(f : ℕ) * n, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [pow_mul]
    rw [hq] at hx
    exact hx

theorem constantsClosure_eq (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    (hp : p.Prime) : GeometricTowerFields.kk p K = closureConstantSubfield ka K := by
  show Subfield.closure _ = Subfield.closure _
  rw [setEq p ka K hp]

theorem adjClosure (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (s : Set Ω) :
    IntermediateField.adjoin K ((Subfield.closure s : Subfield Ω) : Set Ω) =
      IntermediateField.adjoin K s := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    exact Subfield.closure_le.2 (IntermediateField.subset_adjoin K s)
  · exact IntermediateField.adjoin.mono K _ _ Subfield.subset_closure

theorem constantExtension_eq (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    (hp : p.Prime) : GeometricTowerFields.LL p K = ConstantFieldCompositum₃ ka K := by
  show IntermediateField.adjoin K _ = IntermediateField.adjoin K _
  rw [constantsClosure_eq p ka K hp]
  exact adjClosure K _ _

end GeometricTowerConstants
end G
end PadicSections

end
