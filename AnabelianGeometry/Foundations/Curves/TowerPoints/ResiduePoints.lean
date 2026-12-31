import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTowerPoints

open B HR GenusZeroSpecialisation Fin0

def LiesOverResiduePoint {K : Type} [Field K] (l : ℕ) (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring (TM K l))
    (x : HE.Cl K) : Prop :=
  (∀ c, cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ V ↔ c ∈ u) ∧ u.valuation x = 1 ∧ u.valuation (1 - x) = 1 ∧
    V.valuation (tM l (GenusZeroFrobeniusCriterion.a3 K) - cM l (GenusZeroFrobeniusCriterion.a3 K) x) < 1

def S₂ : Set (ValuationSubring ℚ) := {v | v.valuation 2 < 1}

end TwoAdicTowerPoints
end G
end PadicSections
