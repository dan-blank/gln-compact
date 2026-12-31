import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.PolydiscBundle
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Properties

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ Filter Topology Finsupp

noncomputable section

section Basic

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]

def natEquivOneVarExponent : ℕ ≃ (Fin 1 →₀ ℕ) where
  toFun n := single 0 n
  invFun I := I 0
  left_inv n := by simp
  right_inv I := (finOne_eq_single I).symm

abbrev oneVarMvSeriesCoeff (f : MvPowerSeries (Fin 1) Cp) (n : ℕ) : Cp := coeff (single 0 n) f

theorem single_fin_one_prod_pow (r : ℝ) (n : ℕ) :
    (single (0 : Fin 1) n).prod (fun i e => (fun _ : Fin 1 => r) i ^ e) = r ^ n := by
  rw [prod_single_index (by simp)]

theorem map_cofinite : map natEquivOneVarExponent (cofinite : Filter ℕ) = cofinite :=
  le_antisymm natEquivOneVarExponent.injective.tendsto_cofinite natEquivOneVarExponent.surjective.le_map_cofinite

theorem mem_tateAlgebraEqualRadius_iff_tendsto (r : ℝ) (f : MvPowerSeries (Fin 1) Cp) :
    f ∈ tateAlgebraEqualRadius Cp 1 r ↔ Tendsto (fun n : ℕ => ‖oneVarMvSeriesCoeff f n‖ * r ^ n) atTop (𝓝 0) := by
  change IsRestricted (fun _ : Fin 1 => r) f ↔ _
  rw [IsRestricted, ← map_cofinite, tendsto_map'_iff, Nat.cofinite_eq_atTop]
  refine Iff.of_eq ?_
  congr 1
  funext n
  simp only [Function.comp_apply]
  show ‖coeff (single 0 n) f‖ * (single (0 : Fin 1) n).prod _ = _
  rw [single_fin_one_prod_pow]

theorem discGaussNorm_eq_iSup (r : ℝ) (f : MvPowerSeries (Fin 1) Cp) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) f = ⨆ n : ℕ, ‖oneVarMvSeriesCoeff f n‖ * r ^ n := by
  unfold polyradiusGaussNorm gaussNorm
  rw [← natEquivOneVarExponent.iSup_comp]
  congr 1
  funext n
  show ‖coeff (single 0 n) f‖ * (single (0 : Fin 1) n).prod _ = _
  rw [single_fin_one_prod_pow]

theorem discGaussNorm_le_of_forall_coeff (r C : ℝ) (hC : 0 ≤ C) (f : MvPowerSeries (Fin 1) Cp)
    (h : ∀ n, ‖oneVarMvSeriesCoeff f n‖ * r ^ n ≤ C) : polyradiusGaussNorm (fun _ : Fin 1 => r) f ≤ C := by
  rw [discGaussNorm_eq_iSup]
  exact Real.iSup_le h hC

theorem norm_oneVarCoeff_mul_pow_le_gaussNorm (r : ℝ) (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r)
    (n : ℕ) : ‖oneVarMvSeriesCoeff f n‖ * r ^ n ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  rw [discGaussNorm_eq_iSup]
  have ht := (mem_tateAlgebraEqualRadius_iff_tendsto r f).1 hf
  rw [← Nat.cofinite_eq_atTop] at ht
  exact le_ciSup ht.bddAbove_range_of_cofinite n

theorem discGaussNorm_nonneg (r : ℝ) (f : MvPowerSeries (Fin 1) Cp) :
    0 ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f :=
  gaussNorm_nonneg _ _ _ (fun a => norm_nonneg a)

end Basic

section Binomial

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]

theorem bin_c_le (ι : ℤ_[p] →+* Cp) (hι : ∀ x, ‖ι x‖ ≤ 1) (b : ℤ_[p]) (n : ℕ) :
    ‖oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b) n‖ ≤ 1 := norm_coeff_padicBinomialSeries_le_one ι hι b _

theorem binomialSeries_mem_tateAlgebra (ι : ℤ_[p] →+* Cp) (hι : ∀ x, ‖ι x‖ ≤ 1) (b : ℤ_[p]) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : padicBinomialSeries₂ ι b ∈ tateAlgebraEqualRadius Cp 1 r := by
  rw [mem_tateAlgebraEqualRadius_iff_tendsto]
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  calc ‖oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b) n‖ * r ^ n ≤ 1 * r ^ n :=
        mul_le_mul_of_nonneg_right (bin_c_le ι hι b n) (by positivity)
    _ = r ^ n := one_mul _

theorem bin_c_zero (ι : ℤ_[p] →+* Cp) (b : ℤ_[p]) : oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b) 0 = 1 := by
  rw [oneVarMvSeriesCoeff, coeff_padicBinomialSeries]
  simp

theorem gauss_bin (ι : ℤ_[p] →+* Cp) (hι : ∀ x, ‖ι x‖ ≤ 1) (b : ℤ_[p]) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ ι b) = 1 := by
  refine le_antisymm (discGaussNorm_le_of_forall_coeff r 1 zero_le_one _ fun n => ?_) ?_
  · calc ‖oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b) n‖ * r ^ n ≤ 1 * 1 :=
          mul_le_mul (bin_c_le ι hι b n) (pow_le_one₀ hr0 hr1.le) (by positivity)
            zero_le_one
      _ = 1 := one_mul _
  · have h := norm_oneVarCoeff_mul_pow_le_gaussNorm r _ (binomialSeries_mem_tateAlgebra ι hι b r hr0 hr1) 0
    rwa [bin_c_zero, norm_one, pow_zero, one_mul] at h

end Binomial

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two
