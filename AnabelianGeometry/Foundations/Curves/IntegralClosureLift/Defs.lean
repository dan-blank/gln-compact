import AnabelianGeometry.Foundations.Algebra.PsiTorsion.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FunctionFieldCuspElement

open FrobeniusLevelData

abbrev ReducedCoordinateRing (X : FrobeniusLevelData) : Subalgebra X.k X.K := Algebra.adjoin X.k {X.red X.Dt.y}

end FunctionFieldCuspElement
end Hzk
end G
end PadicSections
