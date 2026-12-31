import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FrattiniImage
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Induction
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.DegreeInvariance

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

section One
variable (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l j : ℕ)
  (S : Set (HPlace K F))

instance k5_galF : IsGalois F (FrattiniLayerField K F E l (j + 1) S) := by
  haveI := isGalois_tower_field K F E l S
  infer_instance

end One

end UltralimitFunctionField
end G
end PadicSections
