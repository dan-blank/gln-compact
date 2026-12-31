import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionTransport

open B FrattiniFrame CompatibleAutomorphismTransport ValuationSubringImage₂ TowerTransport₂ StabilizerTransport

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem unramifiedTower_mono_of_subset (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (h : S₀ ⊆ S₁) :
    twT k L A l S₀ ≤ twT k L A l S₁ := by
  apply iSup_le
  intro E
  exact (le_iSup (fun E : {E : IntermediateField L A // Idx k L A l S₁ E} => E.1)
    ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, fun W h1 h2 h3 => E.2.2.2.2 W h1 h2
      fun ⟨V, hV, e⟩ => h3 ⟨V, h hV, e⟩⟩ : _ ≤ twT k L A l S₁)

end

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
  {thK : k ≃+* k'} {thL : L ≃+* L'} {th : A ≃+* A'}

end RestrictionTransport
end G
end PadicSections
