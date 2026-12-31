import Mathlib
import AnabelianGeometry.Foundations.Families.ExponentCalculus.Statements
import AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Statements
import AnabelianGeometry.Foundations.Families.DefinableFunctions.BasisOrders
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace SupportedGroupRingBracket

def ppS (PP : ValuationSubring Qb) : Subring UnitsGroupRing₂ where
  carrier := {e | ∀ y ∈ e.coeff.support, (y : Qb) ∈ PP}
  mul_mem' := by
    classical
    intro a b ha hb y hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset a b hy)
    simpa using PP.mul_mem _ _ (ha u hu) (hb v hv)
  one_mem' := by
    intro y hy
    have h1 := MonoidAlgebra.support_coeff_one_subset hy
    rw [Finset.mem_one] at h1
    subst h1; simp
  add_mem' := by
    classical
    intro a b ha hb y hy
    rw [MonoidAlgebra.coeff_add] at hy
    rcases Finset.mem_union.1 (Finsupp.support_add hy) with h | h
    exacts [ha y h, hb y h]
  zero_mem' := by intro y hy; simp at hy
  neg_mem' := by
    intro a ha y hy
    rw [MonoidAlgebra.coeff_neg, Finsupp.support_neg] at hy
    exact ha y hy

variable (X : ExponentCalculusContext p l n π)

end SupportedGroupRingBracket
end HR
end G
end PadicSections
