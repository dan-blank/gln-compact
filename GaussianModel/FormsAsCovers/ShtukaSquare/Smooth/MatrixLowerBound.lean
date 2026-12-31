import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Main

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ R : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C₀ C ρ κ b c w t T ℓ μ : ℝ} [Sections R] [MulSemiringAction 𝔾 R] {Y : Geometry R} {y x : R →ₒ S.R} {P : R} {A : Set (Label n)}

namespace Square

theorem len_eq_zero (dim : S.d ≠ 0) {D : ℝ × ℝ} (h : D.2 ≤ 0) : S.G (S.Γ D) ⊥ = 0 := by
  obtain ⟨a, big⟩ := exists_gt (max 0 D.1)
  have lim := ENNReal.tendsto_ofReal (Continuous.tendsto (f := fun b => S.vol * (a * b) ^ S.d) (by fun_prop) 0)
  refine nonpos_iff_eq_zero.1 ((ge_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) (eventually_nhdsWithin_of_forall fun b p => ?_)).trans (by simp [dim]))
  obtain ⟨m, τ, -, e⟩ := IsDenom.theta (S := S) (D := (a, b) - D) (sub_nonneg.2 ⟨le_of_max_le_right big.le, h.trans (le_of_lt p)⟩)
  rw [← S.len_eq (max_lt_iff.1 big).1 p]
  exact (S.G.mono (X' := S.im τ (a, b)) (fun ξ k => ⟨_, sub_add_cancel (a, b) D ▸ S.smul_mem m k, by simp [← mul_smul, e]⟩) (Submodule.map_bot _).le).trans (S.G.map_le ..)

theorem IsSharp.pos (h : S.IsSharp K A ρ κ) (pκ : 0 < κ) : S.IsThick A → 0 < ρ := fun ⟨t, pt, μ, pμ, thick⟩ => lt_of_not_ge fun neg => by
  obtain ⟨r, p, small⟩ := exists_pos_mul_lt pμ (2 ^ S.d)
  obtain ⟨b, x, y, z⟩ := (thick.and ((h.upper r (neg.trans_lt p)).and (eventually_gt_atTop (t / κ)))).exists
  have pb : 0 < b := z.trans' (by positivity)
  replace x := x.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ((S.G.anti_right ((ideal_rels S.space₂ ..).trans_le ideal_le_rel)).trans (colength_eq.ge.trans (y t pt.le))))
  grw [z.le, ← two_mul, mul_pow] at x
  nlinarith [pow_pos pb S.d]

end Square

end FormsAsCovers.Blur.Diagonal
