import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Basic

open Filter

namespace ArtinSoluble.P.Phase.LevelWeights
noncomputable section
variable (p f e : ℕ)

def K (j : ℕ) : ℕ := min (j / (f - 1)) ((j + 1 + e) / f)
def D (j : ℕ) : ℝ := p ^ (f * K f e j) / p ^ (j + 1)
def wt (n : ℕ) : ℝ := ∑ j ∈ .range n, 1.1 * D p f e j

variable {p f e} {j k : ℕ}

@[simp] theorem K_zero : K f e 0 = 0 := by simp [K]
@[simp] theorem wt_zero : wt p f e 0 = 0 := rfl
theorem wt_succ : wt p f e (j + 1) = wt p f e j + 1.1 * D p f e j := Finset.sum_range_succ _ _
theorem K_mono (h : j ≤ k) : K f e j ≤ K f e k := by unfold K; gcongr
theorem D_nonneg : 0 ≤ D p f e j := by unfold D; positivity
theorem le_K (hf : 2 ≤ f) : k ≤ K f e j ↔ f * k ≤ j + k ∧ f * k ≤ j + 1 + e := by
  rw [K, le_min_iff, Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega), Nat.mul_sub_one, mul_comm]
  omega

variable (e j) in
theorem K_spec (hf : 2 ≤ f) : f * K f e j ≤ j + K f e j ∧ f * K f e j ≤ j + 1 + e ∧ j + 1 < f * K f e j + f := by
  have a := (le_K (e := e) (j := j) hf).1 le_rfl
  have b := (le_K (e := e) (j := j) (k := K f e j + 1) hf).not.1 (by omega)
  rw [mul_add] at b
  omega

variable [hp : Fact p.Prime]

theorem frac_le {a b c d : ℕ} (h : a + d ≤ c + b) : (p : ℝ) ^ a / p ^ b ≤ p ^ c / p ^ d := by
  rw [div_le_div_iff₀ (pow_pos pR0 _) (pow_pos pR0 _), ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ pR.le h

variable (hf : 2 ≤ f) (p e j)
include hf

theorem D_le : D p f e j ≤ p ^ e := (frac_le (c := e) (d := 0) (by have := K_spec e j hf; omega)).trans (by simp)
theorem wt_le (h7 : 7 ≤ p) : wt p f e (j + 1) + 1.1 * D p f e j ≤ 0.4 * p ^ K f e j := by
  have h7 : (7 : ℝ) ≤ p := mod_cast h7
  have a (j) : 7 * D p f e j ≤ p ^ K f e j := by
    have : D p f e j ≤ p ^ K f e j / p ^ 1 := frac_le (by have := K_spec e j hf; omega)
    rw [pow_one, le_div_iff₀ pR0] at this
    nlinarith [D_nonneg (p := p) (f := f) (e := e) (j := j)]
  induction j with
  | zero => have := a 0; simp only [wt_succ, wt_zero, K_zero, pow_zero] at *; linarith
  | succ j ih =>
    rw [wt_succ]
    have d0 := D_nonneg (p := p) (f := f) (e := e) (j := j + 1)
    rcases (K_mono (f := f) (e := e) (Nat.le_add_right j 1)).eq_or_lt with h | h
    · have : D p f e j = p * D p f e (j + 1) := by unfold D; rw [← h]; field_simp; ring
      rw [← h]; nlinarith
    · have : (p : ℝ) ^ (K f e j + 1) ≤ p ^ K f e (j + 1) := pow_le_pow_right₀ pR.le h
      rw [pow_succ] at this
      have b := (mul_le_mul_of_nonneg_left h7 (pow_pos (pR0 (p := p)) (K f e j)).le).trans this
      norm_num at ih ⊢
      linarith only [a (j + 1), b, ih, d0, D_nonneg (p := p) (f := f) (e := e) (j := j)]

end
end ArtinSoluble.P.Phase.LevelWeights
