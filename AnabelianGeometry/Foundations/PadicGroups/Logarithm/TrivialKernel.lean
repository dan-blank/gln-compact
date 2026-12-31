import AnabelianGeometry.Foundations.PadicGroups.Logarithm.Existence

namespace PadicSections
namespace G
namespace Hzk
namespace PadicLogTrivialKernel

open PadicDivisibilityBasic PadicDivisibilityCompleteness

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]
  [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

open PadicLogExistence

theorem uniq {g X Y : AA} (hX : IsPadicLog p g X) (hY : IsPadicLog p g Y) : X = Y := by
  rw [← sub_eq_zero]
  apply inter (p := p)
  intro m
  apply cancel (l := m)
  have := sub (hY m) (hX m)
  rw [show m + m = 2 * m by ring, smul_sub]
  convert this using 1; abel

end PadicLogTrivialKernel
end Hzk
end G
end PadicSections
