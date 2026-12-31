import Mathlib
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyData
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Isomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.FrobeniusOnConstants
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FrobeniusAndInertia
import AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import AnabelianGeometry.Foundations.Curves.RigidGeometry.ResidueDiscs.GaussRingReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace FrobeniusOnClosureConstants

open B

variable {p : ℕ} {K : Type} [Field K]

theorem mem_constantField_iff (hp : p.Prime) (hc : CharP (HE.Cl K) p) {x : HE.Cl K} :
    x ∈ kF (K := K) p ↔ x ∈ HE.kSet (K := K) p :=
  ⟨FrobeniusFixedConstants.mem_kF hp hc, fun h => Subfield.subset_closure h⟩

end FrobeniusOnClosureConstants
end HR
end G
end PadicSections
