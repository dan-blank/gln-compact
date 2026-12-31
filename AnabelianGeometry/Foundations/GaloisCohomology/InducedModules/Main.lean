import Mathlib
import AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Defs
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.PlaceRepresentatives

noncomputable section

namespace PadicSections
namespace G
namespace InducedResidueShapiro

open InducedModuleAugmentationCriterion QuotientSectionOrbits

variable {l : ℕ} (D : SdDatum l) (N : Subgroup (DatumQuotientGroup D)) [N.Normal]

local notation3 "ρ " g:max => ((QuotientGroup.mk' (sdJ D) g : DatumQuotientGroup D) : DatumQuotientGroup D ⧸ N)
local notation3 "NP" => N.comap (QuotientGroup.mk' (sdJ D))

end InducedResidueShapiro

open InducedModuleAugmentationCriterion QuotientSectionOrbits InducedResidueShapiro

end G
end PadicSections

end
