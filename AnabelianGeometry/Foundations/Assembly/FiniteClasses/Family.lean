import Mathlib
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.DataEquivalence

noncomputable section

namespace PadicSections
namespace G
namespace GeneralFamilyTypeFiniteness

open FrattiniFrame LabelledGroupData GradedDefinability FrameLevelRelation FamilyLimitIsomorphism

def PrimeCharFamilyHypotheses (F : Fam) : Prop := FamHyp F ∧ F.p.Prime

abbrev fr (F : Fam) (U : Ultrafilter ℕ) : Frame := frame F (GeneralUltralimitsIsomorphic F U) U

end GeneralFamilyTypeFiniteness
end G
end PadicSections
