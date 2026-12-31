import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Defs

noncomputable section

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

def taylorShift {h : ℕ} (z : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) : MvPowerSeries (Fin h) ℂ_[p] :=
  fun I => padicSeriesTaylorCoeff p z f I

def shiftedActionSeries {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)
    (z : Fin h → ℂ_[p]) (i : Fin h) : MvPowerSeries (Fin h) ℂ_[p] :=
  taylorShift p z (latticeActionSubst p act σ (X i)) - C (z i)

def taylorShiftMultiplicative : Prop := ∀ (h : ℕ) (z : Fin h → ℂ_[p]), (∀ i, ‖z i‖ < 1) → ∀ f g : padicIntMvPowerSeries p h,
  taylorShift p z (f * g) = taylorShift p z f * taylorShift p z g ∧
  taylorShift p z (f + g) = taylorShift p z f + taylorShift p z g ∧ taylorShift p z 1 = 1

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
