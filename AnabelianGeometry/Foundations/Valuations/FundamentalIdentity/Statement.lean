import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

namespace PadicSections
namespace G

open B V

def FundamentalIdentityRamification : Prop :=
  ∀ (k F E : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E],
    IsFunField k F → FiniteDimensional F E → Algebra.IsSeparable F E →
    IsFunField k E ∧ ∀ P : HPlace k F, ∃ (S : Finset (HPlace k E)) (e : HPlace k E → ℕ),
      (∀ W, W ∈ S ↔ PlaceLiesOver₅ W P) ∧ (∀ W ∈ S, 0 < e W ∧ LiesOverWithRamificationIndex W P (e W)) ∧
      ∑ W ∈ S, e W = Module.finrank F E

end G
end PadicSections
