import ForMathlib.Elimination.Size
import ForMathlib.Height.Roots

open Set Height NumberField MvPolynomial

namespace Size

variable {g : ℕ}

theorem absoluteValue_le_of_mem_smallPolyValues {R : Type*} [CommRing R] [Nontrivial R]
    (v : AbsoluteValue R ℝ)
    {S : Set R} {M : ℝ} (hM : 1 ≤ M) (hS : ∀ c ∈ S, v c ≤ M) {a : R}
    (ha : a ∈ smallPolyValues g S) :
    v a ≤ (2 * M) ^ g := by
  simpa [mul_pow] using
    ha.seminorm_le_mul_pow v v.map_one.le hM hS

theorem valuation_le_of_mem_smallPolyValues {R Γ : Type*} [CommRing R]
    [LinearOrderedCommMonoidWithZero Γ]
    (v : Valuation R Γ) {S : Set R} {γ : Γ} (one_le : 1 ≤ γ) (hS : ∀ c ∈ S, v c ≤ γ) {a : R}
    (ha : a ∈ smallPolyValues g S) : v a ≤ γ ^ g := by
  rw [smallPolyValues, mem_ofPred] at ha
  generalize 2 ^ g = N at ha
  induction ha with
  | zero => simp
  | one => simp
  | neg _ ih => rwa [v.map_neg]
  | add _ _ iha ihb => exact v.map_add_le iha ihb
  | mul_left hx _ ih => grw [map_mul, pow_succ', hS _ hx, ih]
  | mono _ _ hd ih => exact ih.trans (pow_le_pow_right₀ one_le hd)

theorem abs_le_of_mem_smallPolyValues {K : Type*} [Field K] [NumberField K] (w : Place K)
    {S : Set K} {M : ℝ}
    (hM : 1 ≤ M) (hS : ∀ c ∈ S, w.abs c ≤ M) {a : K} (ha : a ∈ smallPolyValues g S) :
    w.abs a ≤ (2 ^ w.arch * M) ^ g := by
  cases w with
  | infinite v => simpa using absoluteValue_le_of_mem_smallPolyValues _ hM hS ha
  | finite v =>
    lift M to NNReal using zero_le_one.trans hM
    have le := valuation_le_of_mem_smallPolyValues
      (AbsoluteValue.toValuation _ (Place.isNonarchimedean_abs_finite v)) (γ := M) hM hS ha
    simpa [← NNReal.coe_le_coe] using le

end Size
