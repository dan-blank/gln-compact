import Mathlib
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Isomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.DataEquivalence

noncomputable section

namespace PadicSections
namespace G
namespace FamilyTypeFiniteness

open FrattiniFrame LabelledGroupData GradedDefinability FrameLevelRelation LimitIsomorphism₂

abbrev fr (F : Fam) (U : Ultrafilter ℕ) : Frame := frame F (UltralimitsIsomorphic F U) U

end FamilyTypeFiniteness
end G
end PadicSections
