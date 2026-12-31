import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS
import AnabelianGeometry.Foundations.Curves.TowerPoints.ArithmeticAtTwo

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTraceWeights

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0
open Classical

def co {K : Type} [Field K] {C : WeierstrassCurve.Affine K} : C.Point → Option (K × K)
  | .zero => none
  | .some (x := x) (y := y) _ => some (x, y)

def Tq {K : Type} [Field K] {C : WeierstrassCurve.Affine K} (P : ℕ → Fin 2 → C.Point) : Prop :=
  P 0 = 0 ∧ ∀ n, (∀ i, 2 • P (n + 1) i = P n i) ∧ ∀ a : Fin 2 → ℤ, ∑ i, a i • P n i = 0 → ∀ i, (2 : ℤ) ^ n ∣ a i

def ActsByTwoAdicMatrix {K : Type} [Field K] {C : WeierstrassCurve.Affine K} (P : ℕ → Fin 2 → C.Point) (φ : K → K)
    (A : GL (Fin 2) ℤ_[2]) : Prop :=
  ∀ (n : ℕ) (j : Fin 2) (a : Fin 2 → ℤ), (∀ i, (2 : ℤ_[2]) ^ n ∣ A.1 i j - (a i : ℤ_[2])) →
    co (∑ i, a i • P n i) = (co (P n j)).map (Prod.map φ φ)

def IsComplexConjugation₇ (c : HE.GK ℚ) : Prop := ∃ ι : HE.Cl ℚ →+* ℂ, ∀ x, ι (c x) = star (ι x)

def M2 (A : GL (Fin 2) ℤ_[2]) : Prop := ∀ i j, (2 : ℤ_[2]) ∣ (A.1 - 1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j

def IsCyclotomicDeterminant (g : HE.GK ℚ) (A : GL (Fin 2) ℤ_[2]) : Prop :=
  ∀ (n a : ℕ) (ζ : HE.Cl ℚ), ζ ^ 2 ^ n = 1 → (2 : ℤ_[2]) ^ n ∣ A.1.det - (a : ℤ_[2]) → g ζ = ζ ^ a

def CentralizesProjectionKernel₂ (e : TripodPairGroup ℚ 2) : Prop := ∀ f ∈ (Tpi ℚ 2).ker, e * f = f * e

end TwoAdicTraceWeights
end G
end PadicSections
