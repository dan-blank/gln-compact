import GaussianModel.Ramanujan.Automorphic.BoundedForms.ConvolutionGrowth

noncomputable section
namespace RamanujanBound.Cusp.Bounded
open NumberField MeasureTheory Measure GaussianFoundations.Ideles RamanujanBound.Statement Matrix Topology Filter Function
open scoped Pointwise ENNReal

variable {n : ℕ} {E : Type} [Field E] [NumberField E] {f : GA n E → ℝ} {φ : GA n E → ℂ}

def MeanGrows (s : ℝ) (φ : GA n E → ℂ) : Prop :=
  ∀ C, IsCompact C → ∃ A ≥ 0, ∀ t, ∫⁻ h in C, ‖φ (torus E t * h)‖ₑ ∂haar ≤ .ofReal (A * Real.exp (s * spread t))

theorem MeanGrows.conv {s} (G : MeanGrows s φ) (k : IsKernel f) : Grows s (conv f φ) := by
  intro C c
  obtain ⟨A, p, a⟩ := G _ (c.mul k.2)
  obtain ⟨B, b⟩ := k.2.exists_bound_of_continuous k.1
  have q := (norm_nonneg _).trans (b 1)
  refine ⟨B * A, fun t _ c m => (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
  grw [conv_mul_eq f m, ofReal_norm, enorm_integral_le_lintegral_enorm, mul_assoc, ENNReal.ofReal_mul q, ← a,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun h => by grw [enorm_smul, ← ofReal_norm, b]

end RamanujanBound.Cusp.Bounded
