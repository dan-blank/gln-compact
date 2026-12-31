module
public import AbcConjecture.Preliminaries.WittJets.PoleMass

@[expose] public section

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial ENNReal

namespace Count

lemma mass_mono {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) {A B : Mon n m → Prop}
    (h : ∀ a, A a → B a) : mass x w A ≤ mass x w B := by
  classical
  unfold mass
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : A a
  · simp [ha, h a ha]
  · simp [ha]

lemma cancel {a b : ℝ≥0∞} (k : ℕ) (h : 2 ^ k * a ≤ 2 ^ k * b) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 h

lemma F_ne {n m p : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x < 1) :
    mass (n := n) (m := m) x (jetSigmaWeight p) (fun _ => True) ≠ 0 ∧
    mass (n := n) (m := m) x (jetSigmaWeight p) (fun _ => True) ≠ ⊤ := by
  rw [mass_true]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : jetSigmaWeight p (v.1, v.2.val) ≠ 0 := by
    simp only [jetSigmaWeight]; exact mul_ne_zero (by omega) (pow_ne_zero _ hp.ne')
  exact (tsub_pos_of_lt (pow_lt_one₀ (by positivity) hx hw)).ne'

lemma tsum_half (n : ℕ) : ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i) = 2 ^ n := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  have := tsum_geo (ι := Fin n) (fun _ => (2⁻¹ : ℝ≥0∞))
  rw [this]
  simp [ENNReal.one_sub_inv_two]

end Count

end WittJetsTheory
