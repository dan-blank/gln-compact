import GaussianModel.RankTwo.Automorphic.Twists.RieszMeans
import GaussianModel.RankTwo.Automorphic.Ideals.Counting

noncomputable section
namespace Automorphic.Standard
open Complex Set Filter Topology Metric Twists ComplexConjugate
open scoped Real
variable {ι : Type} [Fintype ι] {L γ g : ℂ → ℂ} {c s : ℂ} {ρ : ι → ℂ}

def mirror (L : ℂ → ℂ) (s : ℂ) : ℂ := conj (L (1 - conj s))

theorem analyticAt_mirror (h : AnalyticAt ℂ L (1 - conj s)) : AnalyticAt ℂ (mirror L) s :=
  (differentiableOn_mirror fun _ m => AnalyticAt.differentiableAt m).analyticAt
    ((Continuous.tendsto (f := fun s => 1 - conj s) (by fun_prop) s).eventually h.eventually_analyticAt)

theorem differentiable_mirror (h : Differentiable ℂ L) : Differentiable ℂ (mirror L) := fun _ => (analyticAt_mirror (h.analyticAt _)).differentiableAt

structure Factor (γ : ℂ → ℂ) (c : ℂ) (ρ : ι → ℂ) : Prop where
  analytic {s : ℂ} : s.re ≤ 1 / 2 → AnalyticAt ℂ γ s
  unit {s : ℂ} : s.re = 1 / 2 → ‖γ s‖ = 1
  step {s : ℂ} : s.re ≤ 1 / 2 → ∀ᶠ z in 𝓝 s, γ (z - 2) = (c * ∏ i, (z - ρ i)) * γ z
  tame : Tame γ (-7 / 2) (1 / 2)

structure Shifts (L : ℂ → ℂ) (c : ℂ) (ρ : ι → ℂ) : Prop where
  entire : Differentiable ℂ L
  tame (a b) : Tame L a b
  divides {s : ℂ} : s.re < 1 / 2 → ∃ Z, AnalyticAt ℂ Z s ∧ L =ᶠ[𝓝 s] Z * mirror L
  step (s : ℂ) : L (s - 2) * mirror L s = (c * ∏ i, (s - ρ i)) * L s * mirror L (s - 2)

namespace Factor
variable (h : Factor γ c ρ)
include h

theorem le {u M D : ℝ} (one : 1 ≤ M) (one' : 1 ≤ D) (e : ‖c‖ ≤ M * rexp (4 * u)) (near : ∀ i, 1 + ‖ρ i‖ ≤ D) (m : s.re ∈ Icc (-3 / 2) (1 / 2)) :
    ‖γ s‖ ≤ rexp (2 * u * (1 / 2 - s.re)) * (M * (6 * D) ^ Fintype.card ι) * (1 + |s.im|) ^ Fintype.card ι := by
  have t : Tame (fun s => exp (2 * u * (s - 1 / 2))) (-3 / 2) (1 / 2) := .of_le (by fun_prop) (rexp (4 * |u|)) 0 fun z ⟨a, b⟩ => by
    simp [norm_exp]; nlinarith only [a, b, neg_abs_le u, abs_nonneg u]
  have sub : Icc (-3 / 2 : ℝ) (1 / 2) ⊆ Icc (-7 / 2) (1 / 2) := Icc_subset_Icc_left (by norm_num)
  have := (Tame.mul ⟨h.tame.1.mono (preimage_mono sub), h.tame.2.imp fun _ h s m => h s (sub m)⟩ t).phragmen (by norm_num) (M := M * D ^ Fintype.card ι)
    (k := Fintype.card ι) (by positivity) (fun z o => ?_) s m
  · rw [norm_mul, norm_exp, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv _ (rexp _), ← Real.exp_neg] at this
    refine this.trans_eq ?_; norm_num; ring_nf
  obtain o | o := o
  · have a := (h.step (s := z + 2) (by simp; linarith)).self_of_nhds
    rw [add_sub_cancel_right] at a
    have : ∏ i, ‖z + 2 - ρ i‖ ≤ ∏ _ : ι, D * (1 + |z.im|) := by
      gcongr with i; grw [norm_sub_le, norm_le_abs_re_add_abs_im]; norm_num [o]; nlinarith [near i, abs_nonneg z.im]
    grw [a, norm_mul, norm_mul, norm_mul, norm_prod, this, e, h.unit (by simp; linarith), norm_exp,
      show (2 * u * (z - 1 / 2)).re = -(4 * u) by simp [o]; ring, Real.exp_neg, Finset.prod_const, mul_pow]
    field_simp; simp
  grw [norm_mul, h.unit o, ← one, ← one', ← abs_nonneg]; simp [norm_exp, o]

end Automorphic.Standard.Factor
