import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.Powers
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.GeneratorUniqueness

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalInertiaGenerator

open B FrattiniFrame

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

open Classical in
def cw (z : ℕ → k) (W : towerPlace k L A l S) : towerGaloisGroup₂ k L A l S :=
  if h : ∃ c, twCan z W c then h.choose else 1

theorem twCan_cw (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z) (W : towerPlace k L A l S) :
    twCan z W (cw z W) := by
  have h : ∃ c, twCan z W c := (canonical_inertia_generators k L A l S hb z hz W).1.exists
  rw [cw, dif_pos h]; exact h.choose_spec

end CanonicalInertiaGenerator
end G
end PadicSections
