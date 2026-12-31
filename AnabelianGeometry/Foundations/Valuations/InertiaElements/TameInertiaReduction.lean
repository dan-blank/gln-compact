import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.InertiaCorrespondence
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Defs

noncomputable section

namespace PadicSections
namespace G

def InertiaGroupClosed : Prop :=
  ∀ (C : Type) [Field C] (w : ValuationSubring (HE.Cl C)) (g : HE.GK C), HE.InertAt g w →
    ∀ y ∈ closure (Subgroup.zpowers g : Set (HE.GK C)), HE.InertAt y w

end G
end PadicSections
