import Mathlib
import AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerIsInertia

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorKummerRoot

open B

variable {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} {S : Set (HPlace k (RatFunc k))}

local notation "E" => twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S

end CanonicalGeneratorKummerRoot

end G
end PadicSections
