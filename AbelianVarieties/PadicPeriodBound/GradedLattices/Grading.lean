import AbelianVarieties.PadicPeriodBound.GradedLattices.CoordinateCuts
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitInequality.Scaling

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open FiniteLengthSystem PP Classical HeightLimitLattices.Gr
namespace Gr
variable {A : Arith} {L : Type} [Field L] [NumberField L] {G P : Type} [Fintype G] [Fintype P]

def ev (d : G → ℕ) (X : Type) (i : ℕ) (a : G × X) : Prop := d a.1 / 2 ^ i % 2 = 0
def bl (d : G → ℕ) (t : Matrix G G ℂ) (i : ℕ) : Matrix G G ℂ := fun a b => if d a / 2 ^ i = d b / 2 ^ i then t a b else 0
variable {d : G → ℕ}
theorem embeddingMatrix_mulVec_coordProj (σ : P → L →+* ℂ) (i x) : embM σ G *ᵥ pv (ev d _ i) x = pv (ev d _ i) (embM σ G *ᵥ x) :=
  mulVec_coordProj (fun a b => by by_cases h : a.1 = b.1 <;> simp [embM, ev, h]) x
theorem numberFieldForm_coordProj_le (i x) : EmbeddingNormSqForm L G (pv (ev d _ i) x) ≤ EmbeddingNormSqForm L G x := by
  rw [EmbeddingNormSqForm, normSqForm_apply, normSqForm_apply, embeddingMatrix_mulVec_coordProj]; exact euclideanForm_coordProj_le _ _
omit [Fintype G] in
theorem dyadic_block_binary_digit_step {t : Matrix G G ℂ} (h : ∀ a b, d a < d b → t a b = 0) (i a b) :
    ((if d b / 2 ^ i % 2 = 0 then bl d t i a b else 0) = if d a / 2 ^ i % 2 = 0 then bl d t (i + 1) a b else 0) ∧
    (¬d b / 2 ^ i % 2 = 0 → bl d t i a b = bl d t (i + 1) a b) := by
  unfold bl
  rcases lt_or_ge (d a) (d b) with l | l
  · simp [h a b l]
  have := Nat.div_le_div_right (c := 2 ^ i) l
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  refine ⟨?_, fun _ => ?_⟩ <;> split_ifs <;> first | rfl | omega
theorem stable_cut {C} {dg : Degree A} (F : FieldLaws dg C L) (i) (S : A.M.Sub (G × B L)) (h : Stable S) :
    Stable (cut (ev d _ i) S) := by
  have e : prj (ev d (B L) i) = ratM (diagonal fun a => if d a / 2 ^ i % 2 = 0 then (1 : L) else 0) := by
    ext ⟨a, x⟩ ⟨b, y⟩
    rw [prj_apply]
    by_cases h : a = b
    · subst h
      by_cases k : d a / 2 ^ i % 2 = 0 <;> simp [ratM, ev, k, Finsupp.single_apply, @eq_comm _ y x, -integralBasis_apply]
    · simp [ratM, h]
  have := F.stable_map (diagonal fun a => if d a / 2 ^ i % 2 = 0 then (1 : L) else 0) S ⊥
  rw [← e] at this
  intro α
  rw [cut, Sub.map_sup]
  exact sup_le_sup (le_inf ((Sub.map_mono _ inf_le_left).trans (h α))
    ((Sub.map_mono _ inf_le_right).trans (this.2 (fun _ => (Sub.map_bot _).le) α))) (this.1 h α)
theorem fam_prj (hd : ∀ a, d a < card G) {z : P → A.M.Sub G}
    (h : ∀ p i, (z p).map (diagonal fun a => if d a = i then (1 : ℚ) else 0) ≤ z p) (i) :
    (fam z).map (prj (ev d _ i)) ≤ fam z := by
  refine pi_map_le _ _ _ fun q' q => ?_
  by_cases e : q' = q
  · subst e
    refine le_trans (le_of_eq ?_) (map_sum_le (fun n : Fin (card G) => if n.1 / 2 ^ i % 2 = 0 then 1 else 0) _ _ _
      fun n => h q'.1 n)
    congr 1
    ext a b
    rw [of_apply, prj_apply, Matrix.sum_apply, Finset.sum_eq_single ⟨d a, hd a⟩ (fun n _ k => by
      have : d a ≠ n := fun e => k (Fin.ext e.symm)
      simp [diagonal_apply, this]) (by simp)]
    by_cases k : a = b <;> simp [diagonal_apply, ev, k]
  · refine le_trans (le_of_eq ?_) bot_le
    rw [← Sub.map_zero_matrix (z q.1)]
    congr 1
    ext a b
    simp [prj_apply, e]
theorem marg {c H H' C : ℝ} (b : Wa.Bud L G c H) (h : H ^ 2 ≤ H') (C0 : 0 ≤ C) {n : ℕ} (hn : n ≤ 4 * card (G × B L)) [Nonempty G] :
    (4 * (Nat.log 2 (card G) + 1 : ℕ) + 2) * (C * mu (2 * n)) ≤ (8 * c + 6) * (C * (64 * c)) * (H' * card (G × B L)) := by
  have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left b.cH (one_pos.trans_le b.one)
  have k : (Nat.log 2 (card G) : ℝ) ≤ 2 * (c * H) := by
    have a : (2 : ℝ) ^ Nat.log 2 (card G) ≤ card G := by exact_mod_cast Nat.pow_log_le_self 2 card_ne_zero
    have := (Real.log_le_iff_le_exp (by positivity)).2 (a.trans b.card_le)
    rw [Real.log_pow] at this
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (card G))]
  have m : mu (2 * n) ≤ 64 * c * (H * card (G × B L)) := by linarith [mu_two_mul n, b.mu_le' hn]
  have := b.one
  have := mu_nonneg (2 * n)
  calc _ ≤ (8 * c + 6) * H * (C * (64 * c * (H * card (G × B L)))) := by
        gcongr
        push_cast; linarith
    _ = (8 * c + 6) * (C * (64 * c)) * (H ^ 2 * card (G × B L)) := by ring
    _ ≤ _ := by gcongr
end Gr

end PeriodBoundGradedLattices
