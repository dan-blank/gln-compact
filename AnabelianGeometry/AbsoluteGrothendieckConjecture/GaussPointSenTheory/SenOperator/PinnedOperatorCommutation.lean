import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.ActionProperties

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

section Com

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {g : ℕ}
  {Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin g →₀ ℕ) → Fin 1 × (Fin g →₀ ℕ) → ℂ_[p]}

theorem derivation_mulVec₂ {Ed : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} (hEdadd : ∀ f f', Ed (f + f') = Ed f + Ed f')
    (hEdmul : ∀ f f', Ed (f * f') = Ed f * f' + f * Ed f') (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (x : Fin R → MvPowerSeries (Fin g) ℂ_[p]) :
    (fun i => Ed (A.mulVec x i)) = (A.map Ed).mulVec x + A.mulVec (fun i => Ed (x i)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply]
  rw [show Ed (∑ k, A i k * x k) = (AddMonoidHom.mk' Ed hEdadd) (∑ k, A i k * x k) from rfl, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  show Ed (A i k * x k) = _
  rw [hEdmul]

theorem vectorGaussNorm_mulVec_le {r : ℝ} (hr : 0 < r) (M : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p])) (B : ℝ)
    (hB : 0 ≤ B) (hM : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hMB : ∀ i j, polyradiusGaussNorm (fun _ : Fin g => r) (M i j) ≤ B) (x : Fin R → (MvPowerSeries (Fin g) ℂ_[p]))
    (hx : ∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    (∀ i, M.mulVec x i ∈ tateAlgebraEqualRadius ℂ_[p] g r) ∧
      vectorGaussNorm r (M.mulVec x) ≤ B * vectorGaussNorm r x := by
  have happ : ∀ i, M.mulVec x i = ∑ j, M i j * x j := fun i => rfl
  have hm : ∀ i, M.mulVec x i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i => by
    rw [happ]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hM i j) (hx j)
  refine ⟨hm, vectorGaussNorm_le_of_forall_le₂ (mul_nonneg hB (vectorGaussNorm_nonneg₂ x)) fun i => ?_⟩
  rw [happ]
  refine der_gauss_sum hr _ _ (fun j _ => Subring.mul_mem _ (hM i j) (hx j))
    (mul_nonneg hB (vectorGaussNorm_nonneg₂ x)) fun j _ => ?_
  rw [gaussNorm_equalRadius_mul hr (hM i j) (hx j)]
  exact mul_le_mul (hMB i j) (polyradiusGaussNorm_le_vectorGaussNorm₂ x j) (polyradiusGaussNorm_nonneg _ _) hB

theorem eq_zero_of_polyradiusGaussNorm_nonpos₃ {r : ℝ} (hr0 : 0 < r) {f : (MvPowerSeries (Fin g) ℂ_[p])}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (h : polyradiusGaussNorm (fun _ : Fin g => r) f ≤ 0) : f = 0 :=
  (polyradiusGaussNorm_eq_zero_iff (fun _ => hr0) hf).1 (le_antisymm h (polyradiusGaussNorm_nonneg _ _))

theorem map_padicInt_mem_tateAlgebra {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : padicIntMvPowerSeries p g) :
    MvPowerSeries.map (rankOneBaseCp p).ι f ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.bounded_mem (fun _ => ⟨hr0, hr1⟩) (fun t => by
    rw [coeff_map]; exact AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one _)).1

end Com

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
