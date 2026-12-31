import AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

namespace PadicSections
namespace U

def FreeGen.Burnside : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F], IsProP p F →
    ∀ (ι : Type) (x : ι → F), (∀ χ : F →* Multiplicative (ZMod p), IsOpen (χ.ker : Set F) →
      (∀ i, χ (x i) = 1) → ∀ g, χ g = 1) →
    Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F)

end U
end PadicSections
