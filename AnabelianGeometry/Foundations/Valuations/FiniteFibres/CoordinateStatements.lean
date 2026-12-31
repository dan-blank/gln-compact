import Mathlib
import AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements

noncomputable section

namespace PadicSections
namespace G

theorem comap_valuation_lt_one_iff₁₂ {A B : Type} [Field A] [Field B] (f : A →+* B) (W : ValuationSubring B)
    (x : A) : (W.comap f).valuation x < 1 ↔ W.valuation (f x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

end G
end PadicSections
