import Mathlib
import AnabelianGeometry.Foundations.NumberFields.OpenSubgroups.PointConditions

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset
open scoped TensorProduct commutatorElement

instance Subgroup_normal_instance (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) : (UnramifiedOffOrbitsKernel W S).Normal :=
  Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun h => h.1

end CharactersAndValuations
end G
end PadicSections
