import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TorsionPointJets
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorCoefficients

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
  AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}
  {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}

theorem a_E_eq (f : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th f = ∑ i, ((1 + X i) * (∑ j, C (c j (Pi.single i 1)) * th j)) *
      pderiv (R := ℂ_[p]) i f := rfl

theorem a_mulVec_eq {R : ℕ} (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) (l : Fin R) : (T0 *ᵥ v) l = ∑ j, T0 l j * v j := by
  rw [Matrix.mulVec, dotProduct]

theorem a_mulVec_mem {R : ℕ} {r : ℝ} {T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
    (hT0 : ∀ i j, T0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) {v : Fin R → padicComplexPowerSeries p (d + 1 + e)}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) (l : Fin R) :
    (T0 *ᵥ v) l ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := by
  rw [a_mulVec_eq]
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hT0 l j) (hv j)

end

end AbsoluteGrothendieck.GaussPointSenTheory.J
