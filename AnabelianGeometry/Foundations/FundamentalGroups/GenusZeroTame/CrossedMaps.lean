import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

variable {K : Type} [Field K]

def FixesConstants₂ (p : ℕ) (g : HE.GK K) : Prop := ∀ z ∈ HE.kSet (K := K) p, g z = z

end GenusZeroPrimeToP
end G
end PadicSections
