import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.EigenvalueEquation

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries
  Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Coord

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_linearMap_apply_le_sum_norm_mul (f : (ι → ℂ_[p]) →ₗ[ℂ_[p]] (κ → ℂ_[p])) (y : ι → ℂ_[p]) (B : ℝ)
    (hB : ∀ i, ‖y i‖ ≤ B) (t : κ) :
    ‖f y t‖ ≤ (∑ i, ‖f (fun j => if i = j then 1 else 0) t‖) * B := by
  have e : f y t = ∑ i, y i * f (fun j => if i = j then 1 else 0) t := by
    conv_lhs => rw [pi_eq_sum_univ y]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hB i) (norm_nonneg _)

theorem inertia_smul_sum_smul_apply [Fintype κ] (σ : padicInertiaSubgroup p) (c : κ → ℂ_[p]) (e : κ → ι → ℂ_[p]) :
    (fun j => σ • (∑ t, c t • e t) j) = ∑ t, (σ • c t) • fun j => σ • e t j := by
  funext j
  rw [Finset.sum_apply, Finset.sum_apply]
  show MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (∑ t, (c t • e t) j) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rfl

end Coord

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
