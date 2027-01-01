import AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.PolynomialDensity

namespace AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ : ℝ}

theorem polyBoundOnDiscs_singleton_iff (hμ : 0 < μ) (c : CC) (P : CC[X]) (B : ℝ) :
    PLe {c} μ P B ↔ discGaussNorm c μ P ≤ B := by
  simp only [PLe, Finset.mem_singleton, forall_eq]
  unfold discGaussNorm
  rw [← taylor_apply]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_gaussNorm (NormedField.toAbsoluteValue CC) μ (taylor c P)
    rw [hi]; exact h i
  · intro h k
    exact (le_gaussNorm (NormedField.toAbsoluteValue CC) (taylor c P) hμ.le k).trans h

theorem polyBoundOnDiscs_iff_forall_discGaussNorm_le (hμ : 0 < μ) (Γ : Finset CC) (P : CC[X]) (B : ℝ) :
    PLe Γ μ P B ↔ ∀ γ ∈ Γ, discGaussNorm γ μ P ≤ B := by
  constructor
  · intro h γ hγ
    exact (polyBoundOnDiscs_singleton_iff hμ γ P B).1 (fun g hg => by
      rw [Finset.mem_singleton] at hg; subst hg; exact h g hγ)
  · intro h γ hγ
    exact (polyBoundOnDiscs_singleton_iff hμ γ P B).2 (h γ hγ) γ (Finset.mem_singleton_self γ)

theorem discGaussNorm_le_of_norm_sub_le (hμ : 0 < μ) (c c' : CC) (hcc : ‖c - c'‖ ≤ μ) (P : CC[X]) {B : ℝ}
    (hB : 0 ≤ B) (h : discGaussNorm c' μ P ≤ B) : discGaussNorm c μ P ≤ B := by
  have hP : P = taylor (-c') (taylor c' P) := by rw [taylor_taylor, neg_add_cancel, taylor_zero]
  have hb := (polyBoundOnDiscs_singleton_iff hμ c' P B).2 h c' (Finset.mem_singleton_self c')
  rw [hP, taylor_apply, comp_eq_sum_left, Polynomial.sum_def]
  refine discGaussNorm_sum hμ _ _ _ hB fun k _ => ?_
  rw [discGaussNorm_mul₂ hμ, discGaussNorm_C hμ, discGaussNorm_pow hμ]
  have hx : discGaussNorm c μ (X + C (-c')) ≤ μ := by
    rw [C_neg, ← sub_eq_add_neg]
    exact (discGaussNorm_X_sub hμ c c').trans (max_le hcc le_rfl)
  calc ‖(taylor c' P).coeff k‖ * discGaussNorm c μ (X + C (-c')) ^ k
      ≤ ‖(taylor c' P).coeff k‖ * μ ^ k := by
        gcongr
        exact discGaussNorm_nonneg₃ hμ _ _
    _ ≤ B := hb k

end
end AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
