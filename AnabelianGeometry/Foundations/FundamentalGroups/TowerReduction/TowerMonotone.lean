import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B

theorem twUnramOff_mono {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {S S' : Set (HPlace k L)} (h : S ⊆ S') (E : IntermediateField L A)
    (hE : twUnramOff k L A S E) : twUnramOff k L A S' E := by
  intro W hW hk hnot
  refine hE W hW hk fun ⟨V, hV, hWV⟩ => hnot ⟨V, h hV, hWV⟩

theorem twT_mono₂ {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) {S S' : Set (HPlace k L)} (h : S ⊆ S') : twT k L A l S ≤ twT k L A l S' := by
  unfold twT
  refine iSup_le fun E => ?_
  exact le_iSup_of_le ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, twUnramOff_mono h _ E.2.2.2.2⟩ le_rfl

end G
end PadicSections
