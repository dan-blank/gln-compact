import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace V

open B

def RiemannRochCanonicalFiniteClosure : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsAlgebraicOverFiniteField k → IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∃ (K : HDiv k F) (ω : KaehlerDifferential k F),
    ω ≠ 0 ∧ (∀ E : HDiv k F, O.FormIn E ω ↔ -K ≤ E) ∧ HDiv.deg K = 2 * (g : ℤ) - 2 ∧
    ∀ D : HDiv k F,
      (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) = HDiv.deg D + 1 - g

def ResidueMapExists₂ : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ V : HPlace k F, ∃ r : KaehlerDifferential k F →ₗ[k] k, IsResidueMapAt V r

end V
end PadicSections
