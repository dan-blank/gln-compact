import AnabelianGeometry.Foundations.Algebra.PsiTorsion.TorsionCriterion
import AnabelianGeometry.Foundations.Algebra.PsiOperator.CoefficientRingFinite

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace NonunitAtPlace

open FrobeniusLevelData Polynomial NilpotenceDefinitions FrobeniusIteratesInSpan LocalizedSubring ThetaIterateSubring

variable {X : FrobeniusLevelData} {La : Finset X.A} {S : X.A}

theorem F4 (hX : X.IsFrobeniusLevelData) : ∀ v : ValuationSubring X.K, v ≠ ⊤ → X.red X.Dt.y ∈ v →
    v.valuation (X.red ((X.D0.map (algebraMap X.Wk X.A)).eval X.Dt.y)) < 1 →
    Nat.card (IsLocalRing.ResidueField v) = X.q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hX; exact h

end NonunitAtPlace
end Hzk
end G
end PadicSections
