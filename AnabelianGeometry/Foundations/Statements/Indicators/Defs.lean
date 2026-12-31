import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableZeros
import AnabelianGeometry.Foundations.LFunctions.EulerProducts.ProjectionStatement
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family

noncomputable section

namespace PadicSections
namespace G
namespace ObjectSetIndicators

open HR FrattiniFrame LabelledGroupData FrameLevelRelation GradedDefinability GeneralFamilyTypeFiniteness FamilyLimitIsomorphism

open Classical in
def Ind (PP : ValuationSubring Qb) {F : Fam} {A : FrobeniusPointData} (io : A.I → F.I) (pt : ∀ i, A.Pt i ≃ NonCuspidalPlaces F (io i))
    (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)) (s : ℕ) (Z : Set (MarkedFamilyMember F)) : Prop :=
  ∃ e ∈ RR s, ∀ x (hx : x ∈ AXs A s), uMap PP (e x) = if frobeniusPointObject io pt x hx.2.1 ∈ Z then 1 else 0

end ObjectSetIndicators
end G
end PadicSections
