import Mathlib
import AnabelianGeometry.Foundations.Curves.TowerPoints.ArithmeticAtTwo
import AnabelianGeometry.Foundations.GaloisRepresentations.TowerPoints.FrobeniusFixedPoints

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTowerPoints

open B HR GenusZeroSpecialisation Fin0

section

variable {M : Type} [Field M] (κ : HE.Cl ℚ →+* M) {W : Subgroup (HE.GK ℚ)} (σ : W →* RingAut M)

def Fx (N : ℕ) (a : HE.Cl ℚ) (y θ : M) : Prop := θ ^ N * κ a = y ∧ ∀ g, σ g θ = θ

end

def Z2 : Prop := ∀ j < 4, ∀ a < 16, ∀ k < 4, ∀ b < 16,
  (∀ q ∈ [(5, 2), (5, 3), (17, 4), (17, 13)],
    (q.2 ^ j * (1 + q.2) ^ a + q.2 ^ k * (1 + q.2) ^ b) % q.1 = 1) →
  (a = 0 ∧ j ≠ 0 ∨ b = 0 ∧ k ≠ 0 ∨ a = b ∧ (k + 2) % 4 ≠ j) ∧
    ((4 ^ j * 5 ^ a) ^ 2 % 17 = 16 → a = 0 ∧ j % 2 = 1)

end TwoAdicTowerPoints
end G
end PadicSections
