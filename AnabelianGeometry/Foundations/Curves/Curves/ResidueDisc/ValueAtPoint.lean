import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

namespace PadicSections
namespace K

open B V

theorem RDiscC4_res {K L : Type} [Field K] [Field L] [Algebra K L] {V : HPlace K L}
    (hV : V.deg = 1) {a : L} (ha : a ∈ V.1) :
    ∃ c : K, V.1.valuation (a - algebraMap K L c) < 1 := by
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have nz : (Submodule.Quotient.mk one : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    have h1 : V.1.valuation (1 : L) < 1 := h
    rw [map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).1 hV (Submodule.Quotient.mk ⟨a, ha⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h2 : V.1.valuation (c • (1 : L) - a) < 1 := hc
  rw [Algebra.smul_def, mul_one, Valuation.map_sub_swap] at h2
  exact h2

end K
end PadicSections
