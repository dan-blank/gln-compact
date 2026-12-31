import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.TateAlgebra

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  {σ : Type} [Fintype σ] [DecidableEq σ] {r : σ → ℝ} [posPolyradius r]

theorem prod_radius_pow_add_single (i : σ) (I : σ →₀ ℕ) :
    (I + Finsupp.single i 1).prod (r · ^ ·) = I.prod (r · ^ ·) * r i := by
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  simp [Finsupp.prod_single_index]

theorem norm_coeff_pderiv_weighted_le (i : σ) (F : MvPowerSeries σ K) (I : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff I (MvPowerSeries.pderiv (R := K) i F)‖ * I.prod (r · ^ ·) ≤
      ‖MvPowerSeries.coeff (I + Finsupp.single i 1) F‖ *
        (I + Finsupp.single i 1).prod (r · ^ ·) / r i := by
  have hri : 0 < r i := posPolyradius.pos i
  have hP : 0 ≤ I.prod (r · ^ ·) := (tt_radPow_pos I).le
  rw [MvPowerSeries.coeff_pderiv, norm_mul, prod_radius_pow_add_single, mul_div_assoc,
    mul_div_cancel_right₀ _ hri.ne']
  have hn : ‖((I i : K) + 1)‖ ≤ 1 := by
    rw [← Nat.cast_succ]
    exact IsUltrametricDist.norm_natCast_le_one K _
  calc ‖MvPowerSeries.coeff (I + Finsupp.single i 1) F‖ * ‖((I i : K) + 1)‖ * I.prod (r · ^ ·)
      ≤ ‖MvPowerSeries.coeff (I + Finsupp.single i 1) F‖ * 1 * I.prod (r · ^ ·) := by
        gcongr
    _ = _ := by rw [mul_one]

theorem polyradiusTateAlgebra₂.pderiv_restricted (i : σ) (f : polyradiusTateAlgebra₂ K σ r) :
    MvPowerSeries.IsRestricted r (MvPowerSeries.pderiv (R := K) i f.val) := by
  have hinj : Function.Injective fun I : σ →₀ ℕ => I + Finsupp.single i 1 :=
    fun a b h => add_right_cancel h
  have ht : Filter.Tendsto
      (fun I : σ →₀ ℕ => ‖MvPowerSeries.coeff (I + Finsupp.single i 1) f.val‖ *
        (I + Finsupp.single i 1).prod (r · ^ ·) / r i) Filter.cofinite (nhds 0) := by
    have := (f.restricted.comp hinj.tendsto_cofinite).div_const (r i)
    rwa [zero_div] at this
  refine squeeze_zero (fun I => ?_) (fun I => norm_coeff_pderiv_weighted_le i f.val I) ht
  exact mul_nonneg (norm_nonneg _) (tt_radPow_pos I).le

def polyradiusTateAlgebra₂.pd (i : σ) : polyradiusTateAlgebra₂ K σ r →+ polyradiusTateAlgebra₂ K σ r where
  toFun f := polyradiusTateAlgebra₂.mk (MvPowerSeries.pderiv (R := K) i f.val) (polyradiusTateAlgebra₂.pderiv_restricted i f)
  map_zero' := by
    apply polyradiusTateAlgebra₂.ext
    rw [polyradiusTateAlgebra₂.val_mk, polyradiusTateAlgebra₂.val_zero, map_zero]
  map_add' f g := by
    apply polyradiusTateAlgebra₂.ext
    show MvPowerSeries.pderiv (R := K) i (f + g).val =
      MvPowerSeries.pderiv (R := K) i f.val + MvPowerSeries.pderiv (R := K) i g.val
    rw [polyradiusTateAlgebra₂.val_add, map_add]

@[simp] theorem polyradiusTateAlgebra₂.val_pd_eq_pderiv (i : σ) (f : polyradiusTateAlgebra₂ K σ r) :
    (polyradiusTateAlgebra₂.pd i f).val = MvPowerSeries.pderiv (R := K) i f.val := rfl

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
