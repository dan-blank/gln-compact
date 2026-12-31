import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.EndomorphismMatrices
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotC6

open PadicSections.B PadicSections.V

theorem small (K : Type) [Field K] [CharZero K] (hQ : Algebra.IsAlgebraic ℚ K) : IsAlgebraicOverPrimeField K := by
  refine Or.inl ⟨inferInstance, fun x => ?_⟩
  have hq : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
  have hz : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 hq
  obtain ⟨y, hy0, hy⟩ := hz.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rcases Int.natAbs_eq y with h | h
  · have e : ((y.natAbs : ℕ) : K) * x = y • x := by
      conv_rhs => rw [h]
      rw [zsmul_eq_mul, Int.cast_natCast]
    rw [e]; exact hy
  · have e : ((y.natAbs : ℕ) : K) * x = -(y • x) := by
      conv_rhs => rw [h]
      rw [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg]
    rw [e]; exact hy.neg

end YFixQuotC6
end H
end PadicSections
