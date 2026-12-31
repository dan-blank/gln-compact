module

public import AbcConjecture.Foundations.JetTheory.Lifts.Shadow

@[expose] public section

open Filter
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.Step

theorem coe_th {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.th c : ℝ) = s.ti c :=
  Real.coe_toNNReal _ (by unfold Sc.ti; positivity)

theorem ti_add_mul_lam_pow {s : Sc} (h : 0 < s.lam) (a b : ℕ) : s.ti (a + b) * s.lam ^ b = s.ti a := by
  rw [Sc.ti, Sc.ti, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem upperEnd_le_two_mul {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) : (hiN s.eta s.lam : ℝ) ≤ 2 * s.lam := by
  have η₁ : s.eta ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [hiN, Real.coe_toNNReal', max_le_iff, hi]
  exact ⟨by nlinarith, by positivity⟩

end AbcFoundations.JetTheory.Step
