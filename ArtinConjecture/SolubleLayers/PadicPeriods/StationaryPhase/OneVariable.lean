import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Weights
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Lipschitz

open Filter Finset
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase
open LevelWeights LT
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [DecidableEq κ]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}

@[simp] theorem norm_unit (σ : κ →+* T) (a : κˣ) : ‖σ a‖ = 1 := norm_emb σ a.ne_zero

variable (p f) in
def Lin (σ : κ →+* T) (u : T) (w : κˣ → T) : Prop := ‖u‖ < 1 ∧ ∀ a : κˣ, ‖w a - 1 - σ a * u‖ ≤ ‖u ^ p ^ (f - 1)‖

variable {σ : κ →+* T} {u : T} {w : κˣ → T}

theorem Lin.le (h : Lin p f σ u w) (a : κˣ) : ‖w a - 1‖ ≤ ‖u‖ :=
  nle ((h.2 a).trans (by rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) h.1.le (pow_ne_zero _ hp.1.ne_zero))) (by simp)

theorem Lin.one (h : Lin p f σ u w) (a : κˣ) : ‖w a‖ = 1 := none ((h.le a).trans_lt h.1)

variable (f τ) in
structure Scale (e : ℕ) (ϖ : ℝ) : Prop where
  h7 : 7 ≤ p
  hf : 2 ≤ f
  pos : 0 < ϖ
  lt : ϖ < 1
  he : τ.e = 1
  hε : τ.ε ≤ ϖ ^ (10 * f * p ^ e : ℝ)

variable {e : ℕ} {ϖ : ℝ}

theorem fractionalPow_neg_eq_frobeniusIterate_zpow (x : T) {α : IntAwayPrime p} {m l : ℤ} (h : (α : ℚ) = m * p ^ l) : pw x (-α) = frobeniusZPow p l x ^ (-m) := by
  rw [fracPow_neg, fracPow_eq_frobenius_zpow x h, zpow_neg]

namespace Scale
variable (S : Scale f τ e ϖ) {a b : ℝ}
include S

theorem le (h : b ≤ a) : ϖ ^ a ≤ ϖ ^ b := Real.rpow_le_rpow_of_exponent_ge S.pos S.lt.le h
theorem ε (h : a ≤ 10 * p ^ e) : τ.ε ≤ ϖ ^ a := S.hε.trans (S.le (by
  have : (2 : ℝ) ≤ f := mod_cast S.hf
  nlinarith [pow_pos (pR0 (p := p)) e]))

theorem tm {w : T} (h1 : ‖w‖ ≤ 1) (hε : τ.ε ≤ a) (h : ‖w - 1‖ ≤ a) : ‖τ.tm w - 1‖ ≤ a := by
  simpa using τ.sub_le h1 norm_one.le hε (by rwa [τ.normTeichmuller₂, S.he, Real.rpow_one])

theorem root {w : T} (ha : 0 < a) (h : ‖w - 1‖ ≤ ϖ ^ a) (l : ℕ) :
    ‖frobeniusZPow p (-l) w‖ = 1 ∧ ‖frobeniusZPow p (-l) w - 1‖ ≤ ϖ ^ (a / p ^ l) := by
  refine ⟨by rw [norm_frobeniusIterate, none (h.trans_lt (Real.rpow_lt_one S.pos.le S.lt ha)), Real.one_rpow], ?_⟩
  rw [← map_one (frobeniusZPow p (-l)), ← map_sub, norm_frobeniusIterate, div_eq_mul_inv, Real.rpow_mul S.pos.le, zpow_neg, zpow_natCast]
  gcongr

theorem low {j : ℕ} {w : T} (h : ‖w - 1‖ ≤ ϖ ^ (0.6 * p ^ (f * K f e j) : ℝ)) {β : IntAwayPrime p} (hβ : lev β ≤ j) :
    ‖τ.tm (pw w (-β)) - 1‖ ≤ ϖ ^ (wt p f e (j + 1) + 1.1 * D p f e j - wt p f e (lev β)) := by
  have h7 : (7 : ℝ) ≤ p := mod_cast S.h7
  obtain ⟨m, hm⟩ := lev_le'.1 (le_refl (lev β))
  rw [fractionalPow_neg_eq_frobeniusIterate_zpow w hm, ← map_zpow₀]
  have r := S.root (by positivity) ((nzpow (w := w) (S.root (by positivity) h 0).1 (-m)).trans h)
  generalize w ^ (-m) = v at r
  generalize lev β = l at hβ
  induction hβ using Nat.decreasingInduction with
  | self =>
    have d0 := D_nonneg (p := p) (f := f) (e := e) (j := j)
    rw [wt_succ]
    refine S.tm (r j).1.le (S.ε (by linarith [D_le p e j S.hf])) ((r j).2.trans (S.le ?_))
    rw [show (0.6 * p ^ (f * K f e j) / p ^ j : ℝ) = 0.6 * p * D p f e j by unfold D; field_simp; ring]
    nlinarith
  | of_succ l hl ih =>
    have d0 := D_nonneg (p := p) (f := f) (e := e) (j := l)
    have d1 := D_le p e l S.hf
    have b := S.tm (r (l + 1)).1.le (S.ε (a := 0.6 * D p f e l) (by linarith)) ((r (l + 1)).2.trans (S.le (by
      rw [D, mul_div_assoc]; gcongr; exacts [pR.le, K_mono hl.le])))
    have := norm_pow_p_sub hp.1 (τ.le_one (r (l + 1)).1.le) norm_one.le (τ.norm_p.trans (S.ε (a := 1.1 * D p f e l) (by linarith)))
      ((pow_le_pow_left₀ (norm_nonneg _) b _).trans (by
        rw [← Real.rpow_mul_natCast S.pos.le, Nat.cast_pred hp.1.pos]; exact S.le (by nlinarith)))
    rw [← map_pow, ← frobenius_one_eq_pow, frobenius_frobenius, one_pow, show (1 + -(l + 1 : ℕ) : ℤ) = -l by omega] at this
    refine this.trans ((mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg S.pos.le _)).trans ?_)
    rw [← Real.rpow_add S.pos, wt_succ (j := l)]; exact S.le (by linarith)

theorem mult {j : ℕ} {w : T} (h : ‖w - 1‖ ≤ ϖ ^ (0.4 * p ^ K f e j : ℝ)) :
    ‖τ.tm w - 1‖ ≤ ϖ ^ (wt p f e (j + 1) + 1.1 * D p f e j) := by
  have h7 : (7 : ℝ) ≤ p := mod_cast S.h7
  induction j generalizing w with
  | zero =>
    have := wt_le p e 0 S.hf S.h7
    refine S.tm (S.root (by positivity) h 0).1.le (S.ε ?_) (h.trans (S.le this))
    rw [K_zero] at this; linarith [one_le_pow₀ (n := e) (pR (p := p)).le]
  | succ j ih =>
    have d0 := D_nonneg (p := p) (f := f) (e := e) (j := j + 1)
    have d1 := D_le p e (j + 1) S.hf
    rw [wt_succ]
    rcases (K_mono (f := f) (e := e) (Nat.le_add_right j 1)).eq_or_lt with c | c
    · have : D p f e j = p * D p f e (j + 1) := by unfold D; rw [← c]; field_simp; ring
      exact (ih (c ▸ h)).trans (S.le (by nlinarith))
    obtain ⟨r1, r2⟩ := S.root (by positivity) h 1
    have c1 : (p : ℝ) ^ K f e j / p ^ 0 ≤ p ^ K f e (j + 1) / p ^ 1 := frac_le c
    have c2 : D p f e (j + 1) ≤ p ^ K f e (j + 1) / p ^ 1 := frac_le (by have := K_spec e (j + 1) S.hf; omega)
    rw [mul_div_assoc] at r2
    rw [pow_zero, div_one] at c1
    have b := S.tm r1.le (S.ε (a := 0.4 * D p f e (j + 1)) (by linarith)) (r2.trans (S.le (by linarith)))
    have := norm_pow_p_sub hp.1 (τ.le_one r1.le) norm_one.le (τ.norm_p.trans (S.ε (a := 2.2 * D p f e (j + 1)) (by linarith)))
      ((pow_le_pow_left₀ (norm_nonneg _) b _).trans (by
        rw [← Real.rpow_mul_natCast S.pos.le, Nat.cast_pred hp.1.pos]; exact S.le (by nlinarith)))
    rw [← map_pow, ← frobenius_one_eq_pow, frobenius_frobenius, one_pow] at this
    refine le_trans this ((mul_le_mul_of_nonneg_left (ih (r2.trans (S.le (by linarith)))) (Real.rpow_nonneg S.pos.le _)).trans ?_)
    rw [← Real.rpow_add S.pos]; exact S.le (by linarith [D_nonneg (p := p) (f := f) (e := e) (j := j)])
end Scale

end ArtinSoluble.P.Phase
