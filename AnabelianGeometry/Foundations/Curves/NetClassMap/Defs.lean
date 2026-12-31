import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs
import AnabelianGeometry.Foundations.Curves.PlaneNets.BihomogeneousPrime

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

variable (k' F') in
def DegreeZeroClasses : AddSubgroup (Pic k' F') := (DegreeZeroDivisors k' F').map (QuotientAddGroup.mk' (Prin k' F'))

end G
end PadicSections

end
