import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def IsEffectiveDivisorSetOfDegree {F' K' : Type} [Field F'] [Field K'] [Algebra F' K']
    (Si : Finset (B.HPlace F' K')) (n : ℕ) (E : Finset (B.HDiv F' K')) : Prop :=
  ∀ D : B.HDiv F' K', D ∈ E ↔
    (∀ V, 0 ≤ D V) ∧ (∀ V ∈ D.support, V ∉ Si ∧ 0 < V.deg) ∧ D.deg = (n : ℤ)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
