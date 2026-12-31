import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmMatrix
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.LogBinomialSeries
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.InvariantDerivations
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.CocycleEquivariance
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.TaylorCoefficientAction

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}
  {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

def actionOnVariable {h : ℕ} (act' : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)
    (i : Fin h) : padicComplexPowerSeries p h :=
  MvPowerSeries.map (rankOneBaseCp p).ι (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries p (latticeActionMatrixEntry p act') σ i)

theorem map_inertia_log_one_add_X {h : ℕ} (σ : padicInertiaSubgroup p) (i : Fin h) :
    MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (logOneAddX₂ p i) =
      logOneAddX₂ p i := by
  ext I
  rw [coeff_map]
  show MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (logOneAddX₂ p i I) = logOneAddX₂ p i I
  unfold logOneAddX₂
  split_ifs <;> simp [map_div₀]

theorem pderiv_map_padicInt_series {h : ℕ} (φ : ℤ_[p] →+* ℂ_[p]) (m : Fin h) (f : padicIntMvPowerSeries p h) :
    pderiv (R := ℂ_[p]) m (MvPowerSeries.map φ f) = MvPowerSeries.map φ (pderiv (R := ℤ_[p]) m f) := by
  ext J
  rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv, map_mul]
  congr 1
  simp

def cyclotomicEigenvalue (d e : ℕ) (σ : padicInertiaSubgroup p) : Fin (d + 1 + e) → ℂ_[p] :=
  Fin.append (fun _ : Fin (d + 1) => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) (fun _ : Fin e => 1)

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
