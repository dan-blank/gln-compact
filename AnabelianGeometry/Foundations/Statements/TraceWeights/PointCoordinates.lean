import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS
import AnabelianGeometry.Foundations.Curves.TowerPoints.ArithmeticAtTwo

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTraceWeights

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0
open Classical

def IsComplexConjugation₇ (c : HE.GK ℚ) : Prop := ∃ ι : HE.Cl ℚ →+* ℂ, ∀ x, ι (c x) = star (ι x)

def M2 (A : GL (Fin 2) ℤ_[2]) : Prop := ∀ i j, (2 : ℤ_[2]) ∣ (A.1 - 1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j

def IsCyclotomicDeterminant (g : HE.GK ℚ) (A : GL (Fin 2) ℤ_[2]) : Prop :=
  ∀ (n a : ℕ) (ζ : HE.Cl ℚ), ζ ^ 2 ^ n = 1 → (2 : ℤ_[2]) ^ n ∣ A.1.det - (a : ℤ_[2]) → g ζ = ζ ^ a

end TwoAdicTraceWeights
end G
end PadicSections
