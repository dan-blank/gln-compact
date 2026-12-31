import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace V

theorem exists_const_valuation_sub_lt_one₄ {L FL : Type} [Field L] [Field FL] [Algebra L FL] (V : B.HPlace L FL)
    (hV : V.deg = 1) {u : FL} (hu : u ∈ V.1) : ∃ c : L, V.1.valuation (u - algebraMap L FL c) < 1 := by
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have h1 : (Submodule.Quotient.mk one : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    change V.1.valuation 1 < 1 at h
    rw [map_one] at h
    exact lt_irrefl _ h
  have hQ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hV
  obtain ⟨c, hc⟩ := hQ (Submodule.Quotient.mk ⟨u, hu⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hc
  change V.1.valuation (u - c • 1) < 1 at hc
  rwa [Algebra.smul_def, mul_one] at hc

end V
end PadicSections

end
