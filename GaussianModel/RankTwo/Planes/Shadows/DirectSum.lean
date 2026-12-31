import GaussianModel.RankTwo.Planes.Shadows.HeightAndReductions

noncomputable section
namespace RankTwoForms.Planes.Shadow
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Galois Lin.Sub Finset MeasureTheory
open scoped BigOperators
variable {L K : Lin} [World L] [Ranked K] {S R : Set Site} {φ : Spec L K}

section
variable (h : IsLiouvilleReduction φ) {u : Label L ℝ} (w : u.IsUniform) (n : u.In Neutral) (o : u.In (On R)) {x y : GaussianFoundations.Flag (L.Sub Unit)} (a : ∀ t, On Rᶜ (x t))
include h w n o a

theorem IsLiouvilleReduction.dist_stack_le (b : ∀ t, On Rᶜ (y t)) : dist (φ (u.integral x)) (φ (u.integral y)) ≤ dist (hat φ x) (hat φ y) := by
  refine (h.dist_integral_le n o (Label.hasIntegral_flag (o.off <| a ·)) (Label.hasIntegral_flag (o.off <| b ·)) a b).trans ?_
  have i := integrates_dist (hat φ x) (hat φ y)
  rw [w]; exact (setIntegral_le_integral i.integrable (.of_forall fun _ => dist_nonneg)).trans_eq i.eq

theorem IsLiouvilleReduction.meanOn_le_stack (s : x.LawSupportedIn (Set.Icc 0 1)) {E} (e : On Rᶜ E) : (hat φ x).meanOn (φ E) ≤ rk (φ (u.integral x) ⊓ φ E) := by
  have i := Label.hasIntegral_flag (o.off <| a ·)
  have d := h.dist_integral_le n o i (Label.hasIntegral_on o e) a fun _ => e
  have m : ∫ t, rk (φ (x t) ⊓ φ E) ∂u.law = (hat φ x).meanOn (φ E) := w.integral_eq_of_vanishes (fun t p => by simp [not_le.2 p])
    (fun t l => by simp [l, top_unique ((lawSupportedIn_Icc_iff.1 s).1 ▸ x.antitone l)]) fun t l => by simp [(lawSupportedIn_Icc_iff.1 s).2 t l]
  have r (X) : dist (φ X) (φ E) = rk X - 2 * rk (φ X ⊓ φ E) + rk E := by rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]; simp only [Spec.rk_eq]; ring
  have j := integrable_rk (μ := u.law) i.measurable
  have k : Integrable (fun t => 2 * rk (φ (x t) ⊓ φ E)) u.law :=
    ((j.mono' ((Continuous.comp_stronglyMeasurable (g := fun X => rk (φ X ⊓ φ E)) (by fun_prop) i.measurable).aestronglyMeasurable)
      (.of_forall fun t => by rw [Real.norm_of_nonneg (rk_nonneg _), ← φ.rk_eq]; exact rk_mono inf_le_left))).const_mul 2
  simp only [r] at d
  rw [integral_add (by exact j.sub k) (integrable_const _), integral_sub j k, integral_const_mul, m, ← i.rk_eq] at d
  simp only [integral_const, probReal_univ, one_smul] at d; linarith

end

end RankTwoForms.Planes.Shadow
