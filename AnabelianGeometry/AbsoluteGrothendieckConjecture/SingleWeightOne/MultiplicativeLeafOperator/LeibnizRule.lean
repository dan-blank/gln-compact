import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.DerivativeComparison
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.DerivationUniqueness

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g R : ℕ}

section Vn

variable {r : ℝ}

theorem vectorGaussNorm_nonneg₂ (w : Fin R → MvPowerSeries (Fin g) ℂ_[p]) : 0 ≤ vectorGaussNorm r w :=
  Real.iSup_nonneg fun i => polyradiusGaussNorm_nonneg _ _

theorem polyradiusGaussNorm_le_vectorGaussNorm₂ (w : Fin R → MvPowerSeries (Fin g) ℂ_[p]) (i : Fin R) :
    polyradiusGaussNorm (fun _ : Fin g => r) (w i) ≤ vectorGaussNorm r w := by
  unfold vectorGaussNorm
  exact le_ciSup (Set.finite_range (fun i => polyradiusGaussNorm (fun _ : Fin g => r) (w i))).bddAbove i

theorem vectorGaussNorm_le_of_forall_le₂ {w : Fin R → MvPowerSeries (Fin g) ℂ_[p]} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, polyradiusGaussNorm (fun _ : Fin g => r) (w i) ≤ b) : vectorGaussNorm r w ≤ b :=
  Real.iSup_le h hb

theorem vectorGaussNorm_fin_one (f : MvPowerSeries (Fin g) ℂ_[p]) :
    vectorGaussNorm r (fun _ : Fin 1 => f) = polyradiusGaussNorm (fun _ : Fin g => r) f := by
  unfold vectorGaussNorm
  exact ciSup_const

theorem gaussNorm_equalRadius_mul (hr : 0 < r) {f f' : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    polyradiusGaussNorm (fun _ : Fin g => r) (f * f') =
      polyradiusGaussNorm (fun _ : Fin g => r) f * polyradiusGaussNorm (fun _ : Fin g => r) f' :=
  polyradiusGaussNorm_mul (fun _ => hr) hf hf'

theorem gaussNorm_equalRadius_add_le_max (hr : 0 < r) {f f' : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    polyradiusGaussNorm (fun _ : Fin g => r) (f + f') ≤
      max (polyradiusGaussNorm (fun _ : Fin g => r) f) (polyradiusGaussNorm (fun _ : Fin g => r) f') :=
  polyradiusGaussNorm_add_le_max (fun _ => hr) hf hf'

theorem gaussNorm_equalRadius_C (a : ℂ_[p]) :
    polyradiusGaussNorm (fun _ : Fin g => r) (C a : MvPowerSeries (Fin g) ℂ_[p]) = ‖a‖ :=
  polyradiusGaussNorm_C _ a

theorem C_mem_tateAlgebraEqualRadius₄ (a : ℂ_[p]) : (C a : MvPowerSeries (Fin g) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
  MvPowerSeries.isRestricted_C _ a

end Vn

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
