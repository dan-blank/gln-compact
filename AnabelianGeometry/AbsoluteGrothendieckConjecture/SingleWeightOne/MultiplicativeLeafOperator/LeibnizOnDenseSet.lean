import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.DerivativeOperator

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g R : ℕ}

theorem seriesOperatorOfMatrix_zero (c : ℂ_[p]) (Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]) :
    seriesOperatorOfMatrix c Th 0 = 0 := by
  have := seriesOperatorOfMatrix_smul c Th 0 (0 : Fin R → MvPowerSeries (Fin g) ℂ_[p])
  simp only [map_zero, zero_mul] at this
  exact this

theorem seriesOperatorOfMatrix_comb (c : ℂ_[p]) (hc0 : 0 < ‖c‖)
    {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]} (hTh : isNullColMatrix Th)
    {ι' : Type} (s : Finset ι') (a : ι' → ℂ_[p]) (u : ι' → Fin R → MvPowerSeries (Fin g) ℂ_[p])
    (hu : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    seriesOperatorOfMatrix c Th (fun i => ∑ l ∈ s, C (a l) * u l i) =
      fun i => ∑ l ∈ s, C (a l) * seriesOperatorOfMatrix c Th (u l) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact seriesOperatorOfMatrix_zero c Th
  | insert l s hl ih =>
    have e : (fun i => ∑ m ∈ insert l s, C (a m) * u m i) =
        (fun i => C (a l) * u l i) + fun i => ∑ m ∈ s, C (a m) * u m i := by
      funext i; rw [Finset.sum_insert hl]; rfl
    rw [e, seriesOperatorOfMatrix_add c hc0 hTh (fun i => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) (hu l i))
      (fun i => Subring.sum_mem _ fun m _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) (hu m i)),
      seriesOperatorOfMatrix_smul, ih]
    funext i
    rw [Pi.add_apply, Finset.sum_insert hl]

theorem vectorGaussNorm_mul_left_le {r : ℝ} (hr : 0 < r) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) {v : Fin R → MvPowerSeries (Fin g) ℂ_[p]}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    vectorGaussNorm r (fun i => f * v i) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f * vectorGaussNorm r v := by
  refine vectorGaussNorm_le_of_forall_le₂ (mul_nonneg (polyradiusGaussNorm_nonneg _ _) (vectorGaussNorm_nonneg₂ _)) fun i => ?_
  rw [gaussNorm_equalRadius_mul hr hf (hv i)]
  exact mul_le_mul_of_nonneg_left (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_nonneg _ _)

theorem gauss_sub3 {r : ℝ} (hr : 0 < r) {x y z : MvPowerSeries (Fin g) ℂ_[p]}
    (hx : x ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hy : y ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hz : z ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    polyradiusGaussNorm (fun _ : Fin g => r) (x - (y + z)) ≤ max (polyradiusGaussNorm (fun _ : Fin g => r) x)
      (max (polyradiusGaussNorm (fun _ : Fin g => r) y) (polyradiusGaussNorm (fun _ : Fin g => r) z)) := by
  rw [sub_eq_add_neg]
  have hyz : -(y + z) ∈ tateAlgebraEqualRadius ℂ_[p] g r := Subring.neg_mem _ (Subring.add_mem _ hy hz)
  refine (gaussNorm_equalRadius_add_le_max hr hx hyz).trans (max_le_max le_rfl ?_)
  rw [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.der_gauss_neg]
  exact gaussNorm_equalRadius_add_le_max hr hy hz

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
