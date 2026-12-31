import Mathlib
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.NonNormalStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def ArtEnv : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    B.IsFunField ka K →
    ∃ (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
      (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi

end FunctionFieldLFunctionRoots
end G
end PadicSections
