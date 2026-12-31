import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Statements.GenericTower.FrobeniusPush
import AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

theorem exists_open_normal_le_of_isOpen₂ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ N ≤ H := by
  have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨H.normalCore, inferInstance, ?_, Subgroup.normalCore_le H⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (H.normalCore_isClosed (Subgroup.isClosed_of_isOpen H hH))

end G
end PadicSections

end
