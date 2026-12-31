import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Defs
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

noncomputable section

namespace PadicSections
namespace G

open B

def existsRootOfParameterUpToUnit : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l b : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S →
    ∀ (W : towerPlace k L A l S), twOverSet k L S _ W.1 →
    ∀ (V : HPlace k L), W.1.comap (algebraMap L _) = V.1 → ∀ t : L, IsUnif V t →
      ∃ y : twT k L A l S, y ≠ 0 ∧ W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-1 : ℤ)) = 1

end G
end PadicSections

end
