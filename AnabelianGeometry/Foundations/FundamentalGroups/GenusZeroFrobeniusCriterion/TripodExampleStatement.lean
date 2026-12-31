import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.IfStatement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

def GenusZeroFrobeniusCriterion.a3 (K : Type) [Field K] : Fin 3 → Option (HE.Cl K) := ![some 0, some 1, none]

end G
end PadicSections
