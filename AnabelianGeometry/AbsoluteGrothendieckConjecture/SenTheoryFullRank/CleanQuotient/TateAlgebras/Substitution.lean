import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.TateAlgebra
import ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open MvPowerSeries

noncomputable section

variable {K K' : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField K'] [IsUltrametricDist K'] [CompleteSpace K']
  {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {r : σ → ℝ} [posPolyradius r] {r' : τ → ℝ} [posPolyradius r']

def polyradiusTateAlgebra₂.X (i : σ) : polyradiusTateAlgebra₂ K σ r :=
  polyradiusTateAlgebra₂.mk (MvPowerSeries.X i) (by
    rw [MvPowerSeries.X_def]
    exact MvPowerSeries.isRestricted_monomial r _ _)

@[simp] theorem polyradiusTateAlgebra₂.val_X (i : σ) : (polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r).val = MvPowerSeries.X i := rfl


theorem radPow_add (s t : σ →₀ ℕ) :
    (s + t).prod (r · ^ ·) = s.prod (r · ^ ·) * t.prod (r · ^ ·) :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem radPow_single (i : σ) : (Finsupp.single i 1).prod (r · ^ ·) = r i := by
  rw [Finsupp.prod_single_index (h := fun (x1 : σ) (x2 : ℕ) => r x1 ^ x2) (pow_zero _), pow_one]

theorem mvPowerSeries_coeff_X_mul (i : σ) (φ : MvPowerSeries σ K) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.X i * φ) =
      if Finsupp.single i 1 ≤ m then MvPowerSeries.coeff (m - Finsupp.single i 1) φ else 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]

theorem polyradiusTateAlgebra_norm_X_mul (i : σ) (g : polyradiusTateAlgebra₂ K σ r) :
    ‖(polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r) * g‖ = r i * ‖g‖ := by
  have hpos : ∀ k, 0 < r k := posPolyradius.pos
  have hri : 0 < r i := hpos i
  apply le_antisymm
  · rw [polyradiusTateAlgebra₂.norm_def]
    refine (mvPowerSeriesGaussNorm_le_iff hpos _ _ (mul_nonneg hri.le (norm_nonneg g))).2 fun m => ?_
    rw [polyradiusTateAlgebra₂.val_mul, polyradiusTateAlgebra₂.val_X, mvPowerSeries_coeff_X_mul]
    split_ifs with hm
    · have hm' : m = Finsupp.single i 1 + (m - Finsupp.single i 1) := (add_tsub_cancel_of_le hm).symm
      have hP : m.prod (r · ^ ·) = r i * (m - Finsupp.single i 1).prod (r · ^ ·) := by
        conv_lhs => rw [hm']
        rw [radPow_add, radPow_single]
      rw [hP]
      calc ‖MvPowerSeries.coeff (m - Finsupp.single i 1) g.val‖ *
            (r i * (m - Finsupp.single i 1).prod (r · ^ ·))
          = r i * (‖MvPowerSeries.coeff (m - Finsupp.single i 1) g.val‖ *
            (m - Finsupp.single i 1).prod (r · ^ ·)) := by ring
        _ ≤ r i * ‖g‖ := mul_le_mul_of_nonneg_left (mvPowerSeriesGaussNorm_coeff_le hpos g _) hri.le
    · rw [norm_zero, zero_mul]
      exact mul_nonneg hri.le (norm_nonneg g)
  · rw [← le_div_iff₀' hri, polyradiusTateAlgebra₂.norm_def g]
    refine (mvPowerSeriesGaussNorm_le_iff hpos g _ (div_nonneg (norm_nonneg _) hri.le)).2 fun m => ?_
    rw [le_div_iff₀ hri]
    have h1 : ‖MvPowerSeries.coeff (m + Finsupp.single i 1) ((polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r) * g).val‖ *
        (m + Finsupp.single i 1).prod (r · ^ ·) ≤ ‖(polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r) * g‖ :=
      mvPowerSeriesGaussNorm_coeff_le hpos _ _
    rw [polyradiusTateAlgebra₂.val_mul, polyradiusTateAlgebra₂.val_X, mvPowerSeries_coeff_X_mul, if_pos le_add_self,
      add_tsub_cancel_right, radPow_add, radPow_single] at h1
    rw [mul_assoc]
    exact h1

theorem polyradiusTateAlgebra₂.norm_X (i : σ) : ‖(polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r)‖ = r i := by
  have h := polyradiusTateAlgebra_norm_X_mul (K := K) i (1 : polyradiusTateAlgebra₂ K σ r)
  rwa [mul_one, norm_one, mul_one] at h


end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
