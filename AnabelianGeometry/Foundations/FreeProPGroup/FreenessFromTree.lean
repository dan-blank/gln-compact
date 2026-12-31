import AnabelianGeometry.Foundations.FreeProPGroup.TruncatedMagnusMap
import AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

namespace PadicSections
namespace U

theorem FreeOut.closure_eq {F : Type} [Group F] (ι : FreeGroup Bool →* F) :
    Subgroup.closure (Set.range fun i => ι (FreeGroup.of i)) = ι.range := by
  rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure, ← Set.range_comp]
  rfl

end U
end PadicSections
