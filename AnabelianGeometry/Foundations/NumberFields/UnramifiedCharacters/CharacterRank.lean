import Mathlib
import AnabelianGeometry.Foundations.NumberFields.OpenSubgroups.PointConditions

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset

def PS (S : Finset AlgebraicClosurePlace) : Finset AlgebraicClosurePlace := S.filter fun v => v.Fn ∧ v.T2

def RealPlacesOf (S : Finset AlgebraicClosurePlace) : Finset AlgebraicClosurePlace := S.filter fun v => ¬ v.Fn

end CharactersAndValuations
end G
end PadicSections
