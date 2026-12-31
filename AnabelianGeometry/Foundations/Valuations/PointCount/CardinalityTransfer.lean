import Mathlib
import AnabelianGeometry.Foundations.Valuations.PointCount.FieldPullback
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Lemmas
import AnabelianGeometry.Foundations.Curves.ConstantExtension.BaseChangeIsomorphism
import AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.PointsOfPlace
import AnabelianGeometry.Foundations.Curves.PointsOverFiniteFields.ConstantExtensionLemmas
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.ValuationSubrings
import AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.ValuationPullback

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PadicSections
namespace G
namespace PointFiberCount

open KummerReductionSourceData ConstantBaseChange

theorem pow_close {E : Type} [Field E] (V : ValuationSubring E) {x y : E} (hx : x ∈ V) (hy : y ∈ V)
    (h : V.valuation (x - y) < 1) (n : ℕ) (hn : 1 ≤ n) : V.valuation (x ^ n - y ^ n) < 1 := by
  have e := (Commute.all x y).geom_sum₂_mul n
  rw [← e, map_mul]
  have hs : V.valuation (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ 1 :=
    (V.valuation_le_one_iff _).2 (V.sum_mem fun i _ => V.mul_mem _ _ (V.pow_mem hx _) (V.pow_mem hy _))
  calc V.valuation (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) * V.valuation (x - y)
      ≤ 1 * V.valuation (x - y) := mul_le_mul' hs le_rfl
    _ = V.valuation (x - y) := one_mul _
    _ < 1 := h

section transfer

open HE HR

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]
  (Lb : Type) [Field Lb] [Algebra (kF (K := K) p) Lb] {k : Type} [Field k]
  (ι : kF (K := K) p ≃+* AlgebraicClosure k)

theorem const_mem (W : ValuationSubring Lb) (d : kF (K := K) p) : algebraMap (kF (K := K) p) Lb d ∈ W := by
  obtain ⟨n, hn, h⟩ := ConstantExtensionLift.mem_kSet p d
  have h2 : 2 ≤ p ^ n := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)
  refine ConstantExtensionComap.mem_of_pow W h2 ?_
  rw [← map_pow]; congr 1; exact Subtype.ext (by simpa using h)

end transfer

end PointFiberCount
end G
end PadicSections
