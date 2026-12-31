import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableFunctions
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeightedAbstractCalculus
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData

noncomputable section

namespace PadicSections
namespace G
namespace HR

open FrattiniFrame

def NonCuspidalPlaces (F : Fam) (i : F.I) : Type := {V : B.HPlace F.k (F.L i) // ∀ c, V ≠ F.S i c}

def frobeniusPointObject {F : Fam} {A : FrobeniusPointData} (io : A.I → F.I) (pt : ∀ i, A.Pt i ≃ NonCuspidalPlaces F (io i)) {r : ℕ} (x : PointTupleWithDegree A r)
    (h : Function.Injective x.2.2) : MarkedFamilyMember F where
  i := io x.1
  s := r
  P := fun j => (pt x.1 (x.2.2 j)).1
  inj := fun _ _ hab => h ((pt x.1).injective (Subtype.ext hab))
  off := fun a c => (pt x.1 (x.2.2 a)).2 c

end HR
end G
end PadicSections
