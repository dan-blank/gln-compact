import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeightedAbstractCalculus

noncomputable section

namespace PadicSections
namespace G
namespace SmallFibreProjection

open HR

def rk {M : Type} [Monoid M] (e : MonoidAlgebra ℤ M) : ℤ := e.coeff.sum fun _ m => m

end SmallFibreProjection
end G
end PadicSections
