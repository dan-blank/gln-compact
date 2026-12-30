import AbcConjecture.NumberFields.OneSidedEstimates.Calculus
import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

namespace AbcNumberFields.OneSided
def linearBound (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.LiftsS.linearOrder n * 530)
end AbcNumberFields.OneSided

noncomputable section
namespace AbcNumberFields.OneSided
open E AbcFoundations LiftsS

def LinearLevel : Prop := ∀ {A : Arith} (d : Degree A), d.HeightLaws 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((mW 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (linearOrder n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : Lev d n, Num S (linearOrder n) J t ∧
    Big n (linearOrder n) (linearOrder n * 530) S.c₀ J t ∧ S.sizes = 𝔖
def LinearScale : Prop := ∀ (n : ℕ) (Q J : ℝ), 0 < n → 1 ≤ Q → (Q * 3 ^ (100 * n ^ 2)) ^ (linearOrder n * 530) ≤ J →
  ∃ t : ℝ, Q ≤ t ∧ t ^ (linearOrder n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t
def TowerBound : Prop := ∀ j : ℕ, 2 ≤ j → Sharp.heightBound (calcBound linearBound) j ≤ AbcVojtaHyperbolicity.tower 2 (12 * j + 65)

end AbcNumberFields.OneSided
