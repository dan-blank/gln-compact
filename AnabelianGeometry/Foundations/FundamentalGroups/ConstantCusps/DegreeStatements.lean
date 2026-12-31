import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

def OpenSubgroupActsOnConstants : Prop := ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], p.Prime → B.IsFunField ka K → ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) →
    ∃ f : ℕ, 1 ≤ f ∧ (∀ s ∈ H, ∀ x ∈ HE.kSet (K := K) p, x ^ (p ^ f) = x → s x = x) ∧
      ∃ g ∈ H, ∀ x ∈ HE.kSet (K := K) p, g x = x ^ (p ^ f)

end HR
end G
end PadicSections
