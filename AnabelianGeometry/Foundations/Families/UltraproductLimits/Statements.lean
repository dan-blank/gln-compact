import Mathlib
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family

noncomputable section

namespace PadicSections
namespace G
namespace LimitIsomorphismProperties

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness UltralimitFunctionField

def ExtensionExists : Prop := ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ o : MarkedFamilyMember F, ∃ x, Ext F o x

end LimitIsomorphismProperties
end G
end PadicSections
