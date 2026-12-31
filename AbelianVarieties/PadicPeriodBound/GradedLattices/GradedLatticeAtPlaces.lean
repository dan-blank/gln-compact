import AbelianVarieties.PadicPeriodBound.GradedLattices.OperatorsAlongChain
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.OperatorsAtPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
namespace Pl
open Scale Gr FiniteLengthSystem Soft PP Tower Tower.Sight
variable {A : Arith} {G J : Type} [Fintype G] [Fintype J]

theorem val_pi (S : J → A.M.Sub G) : val (Sub.pi S : A.M.Sub (G × J)) = ∑ i, val (S i) := length_pi₂ S
theorem isChain_pi {c : ℕ → A.M.Sub G} {m : ℕ} (h : Chn c m) : Chn (fun b => (Sub.pi fun _ => c b : A.M.Sub (G × J))) m := by
  refine ⟨fun a b l => Sub.pi_mono fun _ => h.1 l, top_le_iff.1 fun x _ => Sub.mem_pi.2 fun _ => ?_,
    (ValLat.eq_of_le_of_val_le bot_le ?_).symm⟩
  · rw [h.2.1]; trivial
  · simp only [val_pi, h.2.2, RkLat.val_bot, Finset.sum_const_zero, le_refl]
theorem gradedJoinVal_pi (c : ℕ → A.M.Sub G) (m : ℕ) (x y : J → A.M.Sub G) :
    jt (fun b => (Sub.pi fun _ => c b : A.M.Sub (G × J))) m (Sub.pi x) (Sub.pi y) = ∑ i, jt c m (x i) (y i) := by
  unfold jt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Sub.pi_inf, ← Sub.pi_inf, ← Sub.pi_sup, ← Sub.pi_sup, val_pi, val_pi, Finset.sum_sub_distrib]
  try rfl
theorem sum_bool (f : J → ℝ) : ∑ p : J × Bool, f p.1 = 2 * ∑ p, f p := by
  simp [Fintype.sum_prod_type, Finset.mul_sum]

variable {T : Tower} {S : T.Sight} {H₁ : ℕ → ℝ} {n : ℕ → ℕ}
theorem w_mul (j) : S.s.w j = card (T.G j) * (card (S.P j) * 2) := by
  rw [S.w_eq, card_prod, card_prod, card_bool]; push_cast; rfl
theorem fine_le (hM : Mid T H₁) (hF : Fine S n H₁) (j) : H₁ j ≤ S.s.et j ∧ n j * (H₁ j + Real.log (S.s.r j)) ≤ S.s.et j := by
  have a := hF j
  have b := (hM.1 j).1
  have c := Real.log_nonneg (S.s.r_ge j)
  have d : (0 : ℝ) ≤ n j := Nat.cast_nonneg _
  constructor <;> nlinarith [mul_nonneg d c, mul_nonneg d (zero_le_one.trans b), mul_nonneg (zero_le_one.trans b) c]
def fn (hM : Mid T H₁) (hF : Fine S n H₁) : Fn S.s where
  m j := 2 * n j
  η := H₁
  one j := (hM.1 j).1
  key N hN := by
    obtain ⟨C, hC⟩ := hM.2
    refine (NormalizedTendsto.mul₀ hN (2 * (1 + 2 * |C|))).squeeze ?_
    filter_upwards [(Wb.ev_iff S).2 hC, NormalizedTendsto.eventually_le hN one_pos] with j a b
    have h1 := (hM.1 j).1
    have r1 := S.s.r_ge j
    have w1 := S.s.w_ge j
    have lr := Real.log_nonneg r1
    have p : (card (S.P j) : ℝ) ≤ card (B (T.L j)) := by
      rw [← Module.finrank_eq_card_basis (integralBasis (T.L j)), ← Embeddings.card (T.L j) ℂ]
      exact_mod_cast card_le_of_injective _ (Function.Injective.of_comp (f := InfinitePlace.mk) (S.places j).2)
    have q : S.s.w j ≤ 2 * card (T.G j × B (T.L j)) := by
      rw [w_mul, card_prod]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) (card (T.G j)))]
    have e : (N j : ℝ) ≤ S.s.r j * S.s.w j := by linarith [le_mu (N j), mu_le_errorTerm (S.s.et_pos j).le (N j)]
    generalize (card (T.G j × B (T.L j)) : ℝ) = z at a q
    have l : Real.log (2 * N j + 2) ≤ Real.log (S.s.r j) + 2 * Real.log (2 * z + 2) := by
      rw [two_mul (Real.log _), ← Real.log_mul (by linarith) (by linarith), ← Real.log_mul (by linarith) (by nlinarith)]
      refine Real.log_le_log (by positivity) ?_
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * S.s.w j + 2 ≤ (2 * z + 2) * (2 * z + 2) by nlinarith) (zero_le_one.trans r1)]
    have l' : H₁ j + Real.log (2 * N j + 2) ≤ (1 + 2 * |C|) * (H₁ j + Real.log (S.s.r j)) := by
      nlinarith [a.2, mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans h1), mul_nonneg (abs_nonneg C) lr]
    have u := mul_le_mul_of_nonneg_left l' (show (0 : ℝ) ≤ 2 * n j * N j by positivity)
    have v := mul_le_mul_of_nonneg_left (fine_le hM hF j).2 (show (0 : ℝ) ≤ 2 * (1 + 2 * |C|) * N j by positivity)
    have m := mul_nonneg (show (0 : ℝ) ≤ 2 * (1 + 2 * |C|) by positivity) (mu_nonneg (N j))
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (errorTerm_nonneg (by linarith) _))]
    simp only [er, mu] at m ⊢
    push_cast
    linarith
end Pl

end PeriodBoundGradedLattices
