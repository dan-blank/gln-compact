import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open B V

def ValuationRingConjugacy : Prop :=
  ∀ (K : Type) [Field K] (w₁ w₂ : ValuationSubring (HE.Cl K)),
    w₁.comap (algebraMap K (HE.Cl K)) = w₂.comap (algebraMap K (HE.Cl K)) →
    ∃ σ : HE.GK K, ∀ a, σ a ∈ w₂ ↔ a ∈ w₁

end G
end PadicSections
