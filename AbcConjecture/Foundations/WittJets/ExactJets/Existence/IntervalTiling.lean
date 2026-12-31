module
public import AbcConjecture.Foundations.WittJets.ExactJets.Lifts
public import AbcConjecture.Foundations.Heights.LiftSum.Scale
public import AbcConjecture.Foundations.Heights.LiftSum.Tiling
import AbcConjecture.Foundations.Heights.JetTiling.TilingLaws

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.ExactSetup
open Heights Heights.LiftSum JetTheory

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (hη' : η < 1 / 4)
include hη hη'

theorem wd_le : wd η ≤ η := by linarith [Real.add_one_le_exp (wd η), JetTiling.exp_wd_le hη hη']

theorem lo_mul_wd_le (hx : 0 < x) : lo η x * wd η ≤ hi η x - lo η x := by
  have pos : 0 < 1 - η / 4 := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + η / 2) pos)
  refine (mul_le_mul_of_nonneg_left log (JetTiling.lo_pos hη' hx).le).trans_eq ?_
  rw [lo, hi, mul_sub, mul_assoc, mul_div_cancel₀ _ pos.ne', mul_one]

theorem hi_le (hx : 0 < x) : hi η x ≤ (1 + η) * lo η x := by
  rw [lo, hi, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le

theorem windowFirstMoment_bounds (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * wd η ≤ windowFirstMoment η Λ ∧ windowFirstMoment η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * wd η := by
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l hl => ?_, Finset.sum_le_sum fun l hl => ?_⟩
  all_goals
    have pos := JetTiling.lo_pos hη' (hΛ l hl)
    have le := JetTiling.lo_le_hi hη (hΛ l hl)
    rw [show (hi η l ^ 2 - lo η l ^ 2) / 2 = (hi η l + lo η l) / 2 * (hi η l - lo η l) by ring]
  · rw [sq, mul_assoc]
    exact mul_le_mul (by linarith) (lo_mul_wd_le hη hη' (hΛ l hl)) (mul_nonneg pos.le (JetTiling.wd_nonneg hη hη'))
      (by linarith)
  · refine (mul_le_mul (show _ ≤ (1 + η) * lo η l by linarith [hi_le hη hη' (hΛ l hl)])
      (JetTiling.hi_sub_lo_le hη hη' (hΛ l hl)) (by linarith) (by positivity)).trans_eq (by ring)
end Windows

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (hη' : η < 1 / 4)
include h0 h1 hη hη'

theorem windows_nonempty (hL : 0 < L) (small : 3 * η < 1 - θ) : (windows θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro empty
  have sum := windows_sum_one h0 h1 hη hη' hL
  rw [empty, Finset.sum_empty, zero_sub, abs_neg] at sum
  exact absurd ((le_abs_self _).trans sum) (not_le.2 (mul_lt_mul_of_pos_right small hL))

theorem windows_subset (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) : ∀ l ∈ windows θ η L, win η l ⊆ WindowInterval p := by
  intro l hl
  obtain ⟨low, high⟩ := windows_mem h0 h1 hη hη' (by linarith) l hl
  refine Set.Ioo_subset_Ioo ?_ (by linarith)
  rw [lo]
  nlinarith

theorem windows_card_wd : (windows θ η L).card * wd η ≤ 2 :=
  (mul_le_mul (windows_card h0 h1 hη hη') (wd_le hη hη') (JetTiling.wd_nonneg hη hη') (by positivity)).trans_eq
    (div_mul_cancel₀ _ hη.ne')
end Side

structure Beside {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (ζ' ζ : Comb W n) : Prop where
  isZeta : IsZeta ζ' (windowFirstMoment η Λ) (kapX₁ η Λ) lam
  exact : Exact ζ' (windowFirstMoment η Λ)
  near : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    Unif (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem Beside.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {lam : ℝ≥0}
    {ζ' ζ ξ' ξ : Comb W n} (h : Beside η Λ lam ζ' ζ) (e' : @ξ' = @ζ') (e : @ξ = @ζ) : Beside η Λ lam ξ' ξ := by
  subst e' e
  exact h

theorem exists_beside {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    {𝒥 : Jets W n η Λ} (h : HasExact 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, win η l ⊆ WindowInterval p)
    (card : Λ.card * wd η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, hi η l ≤ lam) : ∃ ζ', Beside η Λ lam ζ' (tile 𝒥) := by
  obtain ⟨ζ', isZeta, exact, near⟩ := h ne sub lam hl
  refine ⟨ζ', isZeta, exact, fun E a hE => le_of_sq_le_sq ((near E a hE).trans ?_) (by positivity)⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

end AbcFoundations.WittJets.ExactSetup
