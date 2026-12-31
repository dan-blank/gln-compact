import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionBaseChange.Transport

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace FrobeniusPowers

open B PuncturedLineFrobeniusOrbits

variable {k : Type} [Field k] {l n : ℕ} {b : Fin n → Option k}

theorem pow_apply (ph : MarkedLineTower l b ≃+* MarkedLineTower l b) (m : ℕ) (x : MarkedLineTower l b) :
    ((ph : RingAut (MarkedLineTower l b)) ^ (m + 1)) x = ((ph : RingAut (MarkedLineTower l b)) ^ m) (ph x) := by
  rw [pow_succ]; rfl

end FrobeniusPowers
end HR
end G
end PadicSections
