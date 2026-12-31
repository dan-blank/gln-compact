import ForMathlib.CommutativeAlgebra.IntegralExtension.Conjugate
import ForMathlib.Field.Automorphism.Complex
import ForMathlib.Valuation.Extension.Basic
import ForMathlib.LinearAlgebra.Subspace.EchelonBasis
import ForMathlib.Curve.Reduction.Basic
import ForMathlib.Valuation.Inertia.Basic
import ForMathlib.Valuation.Inertia.Basic
import ForMathlib.Valuation.IntegralClosure.Basic

namespace ValuationSubring

variable {E L Ω : Type*} [Field E] [Field L] [Field Ω] [Algebra E L] [Algebra E Ω] [IsAlgClosed Ω]
  {O : ValuationSubring Ω} {O' : ValuationSubring L}

theorem pow_mem_iff (O : ValuationSubring L) {x : L} {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ O ↔ x ∈ O := by
  simp only [← O.valuation_le_one_iff, map_pow, pow_le_one_iff hn]

section

open MulSemiringAction

variable {K G : Type*} [Field K] [Algebra E K] [Group G] [MulSemiringAction G K]
  [SMulCommClass G E K] [TopologicalSpace G] (V : ValuationSubring K)
  (locallyConstant : ∀ b : K, IsLocallyConstant fun g : G ↦ g • b)
include locallyConstant

variable [CompactSpace G] [Algebra.IsInvariant E K G]

omit [TopologicalSpace G] [CompactSpace G] locallyConstant in
instance instIsInvariantSubtypeMemComapAlgebraMapSubalgebraIntegralClosure : Algebra.IsInvariant (V.comap (algebraMap E K))
    (integralClosure (V.comap (algebraMap E K)) K) G where
  isInvariant := fun ⟨c, integral⟩ fixed ↦ by
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := E) c (congr($(fixed ·).1))
    exact ⟨⟨a, mem_of_isIntegral_comap (O := V) integral⟩, rfl⟩

end

end ValuationSubring
