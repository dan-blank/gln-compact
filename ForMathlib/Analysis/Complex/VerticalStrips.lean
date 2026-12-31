import Mathlib

noncomputable section
namespace AnalyticNumberTheory
open Complex Filter
open scoped Classical

structure EntireBoundedInStrips (F : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ F
  bdd : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C

structure EntirePolyGrowthInStrips (F : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ F
  bdd : ∀ a b : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C * (1 + ‖s‖) ^ N

def ExpGrowthInStrips (E : ℂ → ℂ) : Prop :=
  ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C * Real.exp (C * |s.im|)

theorem entireBoundedInStrips_of_weakFEPair (P : WeakFEPair ℂ) : EntireBoundedInStrips P.Λ₀ := by
  refine ⟨P.differentiable_Λ₀, fun a b => ?_⟩
  have hc : ∀ s : ℂ, MellinConvergent P.f_modif s := fun s =>
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  have hI : ∀ a : ℝ, MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (a - 1) * ‖P.f_modif t‖) (Set.Ioi 0) := by
    intro a
    refine MeasureTheory.IntegrableOn.congr_fun (hc a).norm (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
    simp [norm_cpow_eq_rpow_re_of_pos ht]
  refine ⟨∫ t in Set.Ioi 0, (t ^ (a - 1) * ‖P.f_modif t‖ + t ^ (b - 1) * ‖P.f_modif t‖), fun s has hsb => ?_⟩
  unfold WeakFEPair.Λ₀ mellin
  refine MeasureTheory.norm_integral_le_of_norm_le ((hI a).add (hI b)) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have e : ‖((t : ℂ) ^ (s - 1)) • P.f_modif t‖ = t ^ (s.re - 1) * ‖P.f_modif t‖ := by
    simp [norm_cpow_eq_rpow_re_of_pos ht]
  have h1 : (0 : ℝ) ≤ t ^ (a - 1) * ‖P.f_modif t‖ := by positivity
  have h2 : (0 : ℝ) ≤ t ^ (b - 1) * ‖P.f_modif t‖ := by positivity
  rw [e]
  rcases le_or_gt 1 t with h | h
  · have := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h (show s.re - 1 ≤ b - 1 by linarith))
      (norm_nonneg (P.f_modif t))
    exact le_add_of_nonneg_of_le h1 this
  · have := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht h.le (show a - 1 ≤ s.re - 1 by linarith)) (norm_nonneg (P.f_modif t))
    exact le_add_of_le_of_nonneg this h2

lemma EntirePolyGrowthInStrips.mul {F G : ℂ → ℂ} (hF : EntirePolyGrowthInStrips F) (hG : EntirePolyGrowthInStrips G) : EntirePolyGrowthInStrips (fun s => F s * G s) :=
  ⟨hF.diff.mul hG.diff, fun a b => by
    obtain ⟨C, N, hC⟩ := hF.bdd a b
    obtain ⟨D, M, hD⟩ := hG.bdd a b
    refine ⟨C * D, N + M, fun s h1 h2 => ?_⟩
    rw [norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (hC s h1 h2) (hD s h1 h2) (norm_nonneg _) ((norm_nonneg _).trans (hC s h1 h2))⟩

theorem ExpGrowthInStrips.exists_nonneg {E : ℂ → ℂ} (h : ExpGrowthInStrips E) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C * Real.exp (C * |s.im|) := by
  obtain ⟨C, hC⟩ := h a b
  refine ⟨|C|, abs_nonneg C, fun s h1 h2 => (hC s h1 h2).trans ?_⟩
  gcongr
  · exact le_abs_self C
  · exact le_abs_self C

theorem ExpGrowthInStrips.mul {E G : ℂ → ℂ} (hE : ExpGrowthInStrips E) (hG : ExpGrowthInStrips G) : ExpGrowthInStrips fun s => E s * G s := by
  intro a b
  obtain ⟨C, hC0, hC⟩ := ExpGrowthInStrips.exists_nonneg hE a b
  obtain ⟨D, hD0, hD⟩ := ExpGrowthInStrips.exists_nonneg hG a b
  refine ⟨max (C * D) (C + D), fun s h1 h2 => ?_⟩
  rw [norm_mul]
  calc ‖E s‖ * ‖G s‖ ≤ (C * Real.exp (C * |s.im|)) * (D * Real.exp (D * |s.im|)) :=
        mul_le_mul (hC s h1 h2) (hD s h1 h2) (norm_nonneg _) (by positivity)
    _ = (C * D) * Real.exp ((C + D) * |s.im|) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ _ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _

end AnalyticNumberTheory
