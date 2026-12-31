import Mathlib
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FixedPlaceCountSplit

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

def PlaceFibreCardEqDegree : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
    (∀ x : HPlace (kk p K) (LL p K), piK p K x ≠ ⊤) ∧
    ∀ s : ValuationSubring K, s ≠ ⊤ →
      {x : HPlace (kk p K) (LL p K) | piK p K x = s}.Finite ∧
      {x : HPlace (kk p K) (LL p K) | piK p K x = s}.ncard = placeDegreeLog (Nat.card ka) s ∧
      1 ≤ placeDegreeLog (Nat.card ka) s

def PowFixesPlaceIffDegreeDvd : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
    ∀ σ : HE.GK K, (∀ c : kk p K, σ (c : HE.Cl K) = (c : HE.Cl K) ^ Nat.card ka) →
    ∀ j : ℕ, 1 ≤ j → ∀ x : HPlace (kk p K) (LL p K),
      ((∀ a b : LL p K, (σ ^ j) (a : HE.Cl K) = (b : HE.Cl K) → (a ∈ x.1 ↔ b ∈ x.1)) ↔
        placeDegreeLog (Nat.card ka) (piK p K x) ∣ j)

end FixedPlaceCountSplit
end G
end PadicSections
