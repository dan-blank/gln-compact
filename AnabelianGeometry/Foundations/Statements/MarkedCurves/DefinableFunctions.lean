import Mathlib
import AnabelianGeometry.Foundations.Families.UltraproductLimits.RationalFamily
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace HR

open FrattiniFrame FamilyLimitIsomorphism ProjectiveLineFamily UltralimitFunctionField

def definableFunctionRing (F : Fam) (r : ℕ) : Subring (MarkedFamilyMember F → F.k) where
  carrier := {ta | ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite → ∀ (s t : ℕ → MarkedFamilyMember F)
    (Th : LimIso F U s t), Th.n0 = r → Th.thK (mk U fun i => ta (s i)) = mk U fun i => ta (t i)}
  zero_mem' := by
    intro U _ s t Th _
    change Th.thK (Ideal.Quotient.mk _ 0) = Ideal.Quotient.mk _ 0
    simp
  one_mem' := by
    intro U _ s t Th _
    change Th.thK (Ideal.Quotient.mk _ 1) = Ideal.Quotient.mk _ 1
    simp
  add_mem' := by
    intro a b ha hb U hU s t Th hn
    change Th.thK (Ideal.Quotient.mk _ ((fun i => a (s i)) + fun i => b (s i))) =
      Ideal.Quotient.mk _ ((fun i => a (t i)) + fun i => b (t i))
    rw [map_add, map_add, map_add, ha U hU s t Th hn, hb U hU s t Th hn]
  mul_mem' := by
    intro a b ha hb U hU s t Th hn
    change Th.thK (Ideal.Quotient.mk _ ((fun i => a (s i)) * fun i => b (s i))) =
      Ideal.Quotient.mk _ ((fun i => a (t i)) * fun i => b (t i))
    rw [map_mul, map_mul, map_mul, ha U hU s t Th hn, hb U hU s t Th hn]
  neg_mem' := by
    intro a ha U hU s t Th hn
    change Th.thK (Ideal.Quotient.mk _ (-fun i => a (s i))) = Ideal.Quotient.mk _ (-fun i => a (t i))
    rw [map_neg, map_neg, map_neg, ha U hU s t Th hn]

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

end HR
end G
end PadicSections
