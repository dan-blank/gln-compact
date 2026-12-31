import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniClosedOpen

open B

theorem isClosed_frattiniSeries (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ∀ j, IsClosed (FrattiniFrame.frattiniSeries₂ G l j : Set G)
  | 0 => by rw [FrattiniFrame.frattiniSeries₂]; exact isClosed_univ
  | j + 1 => by rw [FrattiniFrame.frattiniSeries₂]; exact Subgroup.isClosed_topologicalClosure _

theorem open_of_fin {F T : Type} [Field F] [Field T] [Algebra F T] [IsGalois F T]
    (H : Subgroup (T ≃ₐ[F] T)) (hH : IsClosed (H : Set (T ≃ₐ[F] T)))
    (hfin : FiniteDimensional F (IntermediateField.fixedField H)) : IsOpen (H : Set (T ≃ₐ[F] T)) := by
  have e := InfiniteGalois.fixingSubgroup_fixedField (k := F) (K := T) ⟨H, hH⟩
  have ho := IntermediateField.fixingSubgroup_isOpen (IntermediateField.fixedField H)
  rw [show (IntermediateField.fixedField H).fixingSubgroup = H from e] at ho
  exact ho

end FrattiniClosedOpen
end G
end PadicSections
