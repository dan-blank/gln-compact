import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace V

open B

section
variable {L FL F : Type} [Field L] [Field FL] [Field F] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F]

theorem TowAbB_deg1 {V : HPlace L FL} (hV : V.deg = 1) {a : FL} (ha : a ∈ V.1) :
    ∃ ℓ : L, V.1.valuation (a - algebraMap L FL ℓ) < 1 := by
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have nz : (Submodule.Quotient.mk one : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    have h1 : V.1.valuation (1 : FL) < 1 := h
    rw [map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨ℓ, hℓ⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).1 hV
    (Submodule.Quotient.mk ⟨a, ha⟩)
  refine ⟨ℓ, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hℓ
  have h2 : V.1.valuation (ℓ • (1 : FL) - a) < 1 := hℓ
  rw [Algebra.smul_def, mul_one, Valuation.map_sub_swap] at h2
  exact h2

variable (agree : ∀ c : L, algebraMap FL F (algebraMap L FL c) =
    algebraMap (AlgebraicClosure L) F (algebraMap L (AlgebraicClosure L) c))
  {V : HPlace L FL} {W : ValuationSubring F} (hW : W.comap (algebraMap FL F) = V.1)
include agree hW

end

end V
end PadicSections

end
