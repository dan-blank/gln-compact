import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Statement

namespace PadicSections
namespace G

def DenseGenerationOfCharacterCount (l : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (d : ℕ), l.Prime → CgProL l G → CgD l (⊤ : Subgroup G) d →
    ∃ x : Fin d → G, Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G)

end G
end PadicSections
