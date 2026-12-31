import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace SeparablePrimitiveElementExistence

open Polynomial IntermediateField

theorem sep_pow {p : ℕ} (hp : p.Prime) {L Om : Type} [Field L] [Field Om] [Algebra L Om]
    [CharP Om p] {z : Om} (hz : IsAlgebraic L z) : ∃ n, IsSeparable L (z ^ p ^ n) := by
  haveI : CharP L p := (CharP.charP_iff_prime_eq_zero hp).mpr ((algebraMap L Om).injective (by
    rw [map_natCast, CharP.cast_eq_zero, map_zero]))
  have hint : IsIntegral L z := hz.isIntegral
  obtain ⟨n, g, hgs, hge⟩ := Polynomial.exists_separable_of_irreducible p (minpoly.irreducible hint)
    hp.ne_zero
  refine ⟨n, ?_⟩
  have hroot : aeval (z ^ p ^ n) g = 0 := by
    rw [← Polynomial.expand_aeval, hge, minpoly.aeval]
  have hint' : IsIntegral L (z ^ p ^ n) := hint.pow _
  exact hgs.of_dvd (minpoly.dvd L _ hroot)

end SeparablePrimitiveElementExistence
end G
end PadicSections
