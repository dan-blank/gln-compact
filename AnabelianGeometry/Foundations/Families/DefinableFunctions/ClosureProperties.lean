import Mathlib
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyData
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Isomorphism

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame FamilyLimitIsomorphism UltralimitFunctionField

def ValAt {k L : Type} [Field k] [Field L] [Algebra k L] (V : HPlace k L) (Y : L) (a : k) : Prop :=
  (Y ∈ V.1 → V.1.valuation (Y - algebraMap k L a) < 1) ∧ (Y ∉ V.1 → a = 0)

def OrdIs {k L : Type} [Field k] [Field L] [Algebra k L] (V : HPlace k L) (Y : L) (e : ℤ) : Prop :=
  ∃ t : L, V.1.valuation t < 1 ∧ (∀ y : L, V.1.valuation y < 1 → V.1.valuation y ≤ V.1.valuation t) ∧
    V.1.valuation Y = V.1.valuation t ^ e

end HR
end G
end PadicSections
