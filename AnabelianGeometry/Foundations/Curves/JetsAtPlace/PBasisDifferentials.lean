import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G
open PadicSections.B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_valuation_sub_const_lt_one (z : HPlace k F) (hz : z.deg = 1) (a : F) (ha : z.1.valuation a ≤ 1) :
    ∃ c : k, z.1.valuation (a - algebraMap k F c) < 1 := by
  have h1 : (1 : F) ∈ z.ring := z.1.one_mem
  have ha' : a ∈ z.ring := (z.1.valuation_le_one_iff a).1 ha
  set P := (z.max).comap z.ring.subtype
  have hne : (Submodule.Quotient.mk ⟨1, h1⟩ : z.ring ⧸ P) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    change ¬ z.1.valuation 1 < 1
    simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hz (Submodule.Quotient.mk ⟨a, ha'⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  change z.1.valuation (c • (1 : F) - a) < 1 at hc
  rw [← Valuation.map_neg, neg_sub, ← Algebra.algebraMap_eq_smul_one] at hc
  exact hc

end

end G
end PadicSections
