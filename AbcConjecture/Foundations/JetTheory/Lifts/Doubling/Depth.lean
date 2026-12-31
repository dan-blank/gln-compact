module

public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.DoublingStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
open HCone

theorem depth_induction {P : ℕ → ℝ → ℝ → Prop} {Δ Z h : ℝ} {N : ℕ} (hΔ : 0 ≤ Δ) (hh : 0 ≤ h)
    (base : ∀ r z, 10 * Δ ≤ z → z ≤ 30 * Δ → P r 1 z)
    (step : ∀ r < N, ∀ α z, 30 * Δ ≤ z → z ≤ Z → 1 - r * h ≤ α → α ≤ 1 → P r α (z / 2 + Δ) → P (r + 1) (α - h) z) :
    ∀ r ≤ N, ∀ z, 10 * Δ ≤ z → z ≤ Z → z ≤ 30 * Δ * (5 / 3) ^ r → ∃ α, 1 - r * h ≤ α ∧ α ≤ 1 ∧ P r α z := by
  intro r
  induction r with
  | zero => exact fun _ z h₁ _ h₂ => ⟨1, by simp, le_rfl, base 0 z h₁ (by simpa using h₂)⟩
  | succ r ih =>
    intro hr z h₁ h₂ h₃
    rcases le_total z (30 * Δ) with hz | hz
    · exact ⟨1, sub_le_self _ (by positivity), le_rfl, base _ z h₁ hz⟩
    · rw [pow_succ] at h₃
      obtain ⟨α, a₁, a₂, hP⟩ := ih (by omega) (z / 2 + Δ) (by linarith) (by linarith) (by linarith)
      exact ⟨α - h, by push_cast; linarith, by linarith, step r hr α z hz h₂ a₁ a₂ hP⟩

def err (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  s.er (κ + 5) + r * (s.er (κ + 6) + 2 * s.eta * √(wd s.eta) / k + s.er (κ + 5))

theorem size_count {j n z Δ q : ℝ} (hj₀ : 0 ≤ j) (hj : j + 1 ≤ n) (hΔ : 0 ≤ Δ) (h₁ : z / 2 - 1 ≤ q) (h₂ : q ≤ z / 2) :
    (j + 1) * (z / 2 + Δ) + j * (z - q) + q ≤ (j + 1) * z + n * (Δ + 1) := by
  nlinarith [mul_le_mul_of_nonneg_left h₁ hj₀, mul_le_mul_of_nonneg_right hj hΔ]

end AbcFoundations.JetTheory.Double
