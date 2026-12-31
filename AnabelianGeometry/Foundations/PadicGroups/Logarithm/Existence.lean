import AnabelianGeometry.Foundations.PadicGroups.Logarithm.Completeness

namespace PadicSections
namespace G
namespace Hzk
namespace PadicLogExistence

open PadicDivisibilityBasic PadicDivisibilityCompleteness

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]
  [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

theorem step {t : ℕ} (ht : 1 ≤ t) {g : AA} (h : IsDivisibleByPrimePow p t (g - 1)) : IsDivisibleByPrimePow p (t + 1) (g ^ p - 1) := by
  have hb := binom h p
  have e : g ^ p - 1 = ((1 + (g - 1)) ^ p - 1 - p • (g - 1)) + p • (g - 1) := by
    rw [add_sub_cancel]; abel
  rw [e]
  refine add (mono (by omega) hb) ?_
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
  have := smul_pow (p := p) 1 h
  rw [pow_one, add_comm] at this; exact this

end PadicLogExistence
end Hzk
end G
end PadicSections
