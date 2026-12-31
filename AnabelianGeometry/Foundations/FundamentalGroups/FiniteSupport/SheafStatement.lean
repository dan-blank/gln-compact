import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.GoodCharacters
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots HR

def a0 (k' : Type) [Field k'] : Fin 3 → Option k' := ![some 0, some 1, none]

end FiniteSupportSections
end G
end PadicSections
