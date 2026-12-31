import AnabelianGeometry.Foundations.ModuliSpaces.FrobeniusMatching.FixedClasses
import AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.Unipotence

namespace PadicSections
namespace G
namespace FrobeniusMatchingMonomialMatrix
open B HR LabelledCurveModuli FixedPointSeriesCongruence
noncomputable section
def Up {k k' : Type} [Field k] [Field k'] {n : ℕ} (X : Cu k n) (X' : Cu k' n) (θ : X.L →+* X'.L)
    (up : HPlace k X.L → HPlace k' X'.L) : Prop := ∀ V V', up V = V' ↔ ∀ f, f ∈ V.1 ↔ θ f ∈ V'.1
end
end FrobeniusMatchingMonomialMatrix
end G
end PadicSections
