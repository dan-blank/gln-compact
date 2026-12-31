import GaussianModel.RankTwo.Square.Margins.SmoothProfiles
import GaussianModel.RankTwo.Square.Kernels.Energy

namespace RankTwoForms.Square
open GaussianFoundations Lin.Sub Real
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {φ ψ : Posn → ℝ} {R M a b a' b' w w' : ℝ}

variable (Q) in
structure Margin (φ : Posn → ℝ) (a b : ℝ) : Prop where
  tame : Q.Tame φ
  mass_le : mass φ ≤ a
  comass_le : comass φ ≤ b
  slopes (F : Q.Factor) {w} : a ≤ w → w ≤ F.width → SlopesGe 0 ⊥ (F.K φ ⊓ F.T w) (-b)

theorem Gentle.tame [Q.Margins] (h : Gentle R M φ) : Q.Tame φ := (Margins.out R).elim fun _ k => (k.2 h).1

variable (Q) in
theorem exists_margin [Q.Margins] (R) : ∃ C > 0, ∀ {M φ}, Gentle R M φ → Q.Margin φ (C * M) (C * M) := by
  obtain ⟨C, p, k⟩ := Margins.out (Q := Q) R
  let ψ := slabStrip (-R - 1, 0) (2 * R + 2) 2 ((2 * |R| + 2) ^ 2)
  have q : Profile ψ := profile_slabStrip (sq_nonneg _)
  have x := q.mass_nonneg; have y := q.comass_nonneg
  refine ⟨C + mass ψ + comass ψ, by positivity, fun {M φ} h => ?_⟩
  have n := h.zero_le
  have le : φ ≤ M • ψ := fun σ => by
    by_cases z : φ σ = 0
    · exact z.trans_le ((q.smul n).1 σ)
    · have := h.near z; have := h.le σ; have := Posn.norm_turn_le σ.2; simp only [ψ, smul_slabStrip, slabStrip_apply, dist_zero_right]; grind
  refine ⟨h.tame, (mass_mono h.profile (q.smul n) le).trans ?_, (comass_mono h.profile (q.smul n) le).trans ?_,
    fun F w m l => ((k h).2 F (by nlinarith) l).mono (by nlinarith)⟩ <;> simp <;> nlinarith

namespace Margin
variable (h : Q.Margin φ a b)
include h

theorem mono (l : a ≤ a') (l' : b ≤ b') : Q.Margin φ a' b' :=
  ⟨h.1, h.2.trans l, h.3.trans l', fun F _ m k => (h.4 F (l.trans m) k).mono (neg_le_neg l')⟩

variable (F : Q.Factor) (m : a ≤ w) (l : w ≤ F.width)
include m l

theorem quot (X) : SlopesGe 0 X (F.K φ ⊓ F.T w) (-b) := (h.4 F m l).quot bot_le

variable {F} {G : Q.Factor} (d : Disjoint F.sites G.sites) (l' : w' ≤ G.width)
include d l'

theorem uniform : G.Uniform (w' - b) 0 (rk (F.K φ ⊓ F.T w)) (F.D G φ ⊓ F.T w ⊓ G.T w') := fun χ ψ p q le => by
  have r {χ} (p : Profile χ) (le : mass χ ≤ w' - b) : G.width * rk (F.D G φ ⊓ F.T w ⊓ G.T w' ⊓ G.K χ) =
      (w' - mass χ) * rk (F.K φ ⊓ F.T w) - ht (F.K φ ⊓ F.T w) := by
    rw [inf_right_comm, Factor.D_inf_T d]
    refine (G.raw.rk_Γ_K (F.K φ ⊓ F.T w) p.raw l' ⟨Class.inf _ (F.raw.reg_K _) (Rules.Square.const_reg (F.raw.const_T w)),
      Class.inf _ (F.raw.on_K' d.subset_compl_right) (F.raw.on_T' d.subset_compl_right)⟩).trans ?_
    rw [mass_comp_out, (h.4 F m l).h0_eq (isSubbundlePair_bot (F.bundle_kernel_inf_truncation h.1 w)) (by linarith), ht_bot, rk_bot]; ring
  have e (X : L.Sub Unit) : X.pow Unit = X := by ext; simp
  have x (X Y : L.Sub Unit) : exc X Y = rk X - rk (X ⊓ Y) := by rw [exc]; linarith [rk_sup_add_inf X Y]
  rw [e, e, x, inf_assoc _ (G.K χ), inf_eq_right.2 (G.K_add_le_left p q), mul_sub, r p (by linarith [q.mass_nonneg]),
    r (p.add q) ((mass_add p q).trans_le le), mass_add p q, zero_mul, abs_nonpos_iff]
  ring

end Margin
end RankTwoForms.Square
