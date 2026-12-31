import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyData
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Isomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import AnabelianGeometry.Foundations.Curves.RigidGeometry.ResidueDiscs.GaussRingReduction
import AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace ThreePointRigidity

open B Polynomial

variable {k : Type} [Field k]

local notation "cc" => algebraMap k (RatFunc k)

end ThreePointRigidity
end HR
end G
end PadicSections
