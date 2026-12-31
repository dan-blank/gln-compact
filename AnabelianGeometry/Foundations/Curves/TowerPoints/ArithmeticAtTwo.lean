import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTowerPoints

def IsOddPlace (u : ValuationSubring (HE.Cl ℚ)) : Prop := u ≠ ⊤ ∧ u.valuation (2 : HE.Cl ℚ) = 1

end TwoAdicTowerPoints
end G
end PadicSections
