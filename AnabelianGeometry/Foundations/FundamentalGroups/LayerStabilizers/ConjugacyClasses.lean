import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs

noncomputable section

namespace PadicSections
namespace G
namespace LimitLayerStabilizers

open B LabelledGroupData UltralimitFunctionField

def conjSubgroup {G : Type} [Group G] (x : G) (K : Subgroup G) : Subgroup G :=
  K.map (MulAut.conj x).toMonoidHom

end LimitLayerStabilizers
end G
end PadicSections
