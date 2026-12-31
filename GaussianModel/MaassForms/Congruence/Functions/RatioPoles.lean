import GaussianModel.MaassForms.Congruence.Functions.Poles
import GaussianModel.MaassForms.Curve.Frames.MovingZeros
noncomputable section
namespace Maass.Congruence
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Factor Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {ι κ : Type} [Finite ι] [Finite κ] {E E' : Divisor G P} {δ δ' η : ℝ} {T : Frame Ω G P} {A B M M' N X : Ω.Sub Unit} {Y : Ω.Sub κ}

variable (v) in
structure Zeros (E : Divisor G P) (Y : Ω.Sub κ) (A : Ω.Sub Unit) (δ : ℝ) : Prop where
  div : v.Div E
  out : ∃ N δ', Vanishes v E N A δ' ∧ Nat.card κ * δ' + E.mass * exc Y (N.pow κ) ≤ δ

theorem Zeros.late (h : Zeros v E Y A δ) (d : v.Div E') (a : v.field A) (b : v.const B) (l : A ≤ B) (y : Y ≤ B.pow κ) (p : 0 < η) :
    ∀ᶠ T in late v.toGround, exc (Y ⊓ (T.K E').pow κ) ((v.Γ T A ⊔ B ⊓ T.K (E' + E)).pow κ) ≤ T.unit * (δ + η) := by
  obtain ⟨-, N, δ', h, small⟩ := h
  have : ∀ᶠ T in Factor.late v.toGround, exc (Y ⊓ (T.K 0).pow κ) ((v.Γ T A ⊔ T.K E).pow κ) ≤ T.unit * (δ + η) := by
    obtain ⟨η, p, q⟩ := exists_pos_mul_lt p (Nat.card κ)
    filter_upwards [h η p, eventually_on_compl_sites Y, eventually_on_compl_sites (N.pow κ)] with T h o o'
    have j := T.jets_triangle o o' E (Y ⊓ (T.K 0).pow κ)
    rw [Frame.jets, Frame.jets, (excess_eq_zero₂ (b := T.mark E Y)).2 le_sup_right, zero_div, zero_add, div_le_iff₀ T.unit_pos] at j
    have k : exc (T.mark E (N.pow κ)) ((v.Γ T A ⊔ T.K E).pow κ) ≤ Nat.card κ * (T.unit * (δ' + η)) := by
      refine (excess_sup_le₂ ..).trans ?_
      rw [excess_eq_zero₂.2 (pow_mono le_sup_right), zero_add, ← pow_inf, excess_pow]; gcongr
    refine (excess_triangle₄ ..).trans ((add_le_add j k).trans ?_)
    linarith [mul_le_mul_of_nonneg_left (add_le_add small q.le) T.unit_pos.le]
  filter_upwards [(tendsto_frame_sub d).eventually this, eventually_mem_frames, eventually_dom_of_field a, eventually_on_compl_sites B] with T h m a o
  have g : v.Γ T A ≤ B := (v.Γ_mono T l).trans ((v.Γ_const m b o).trans_le inf_le_left)
  rw [inf_comm B, ← sup_inf_assoc_of_le _ g, pow_inf, excess_inf_right_of_le _ (inf_le_left.trans y)]
  exact (excess_mono₃ (by simp) (pow_mono (sup_le_sup_right ((v.Γ_sub m a d).trans_le inf_le_left) _))).trans h

theorem excess_image_eq (f : Ω.Map ι κ) (X : Ω.Sub ι) (Y) : exc (f.image X) Y = exc X (f.preimage Y) := by
  rw [excess_eq_rank_sub_rank_inf₂, ← f.image_inf_preimage, f.rk_image, f.rk_image, excess_eq_add_of_le X (f.preimage_mono (bot_le (a := Y))), add_sub_cancel_right]

end Maass.Congruence
