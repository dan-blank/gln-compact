import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.PrimitiveClasses.Statement
import AnabelianGeometry.Foundations.GaloisRepresentations.OuterAction.DescentToRationals
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.LocallyCuspidal

noncomputable section

namespace PadicSections
namespace G
namespace PrimitiveClassesOddPrime

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0

def mv {F : Type} [Field F] (k : Fin 3) (x : F) : F := ![x, 1 - x, 1 - x⁻¹] k

def Tm : Prop := ∀ (l q : ℕ) (u : ValuationSubring (HE.Cl ℚ)) (β : HE.Cl ℚ) (e : ℚ), l.Prime → q.Prime → q ≠ l →
  u.valuation (q : HE.Cl ℚ) < 1 → e ≠ 0 → β ^ l = (e : HE.Cl ℚ) → (∀ i, HE.InertAt i u → i β = β) →
    (l : ℤ) ∣ padicValRat q e

end PrimitiveClassesOddPrime
end G
end PadicSections
