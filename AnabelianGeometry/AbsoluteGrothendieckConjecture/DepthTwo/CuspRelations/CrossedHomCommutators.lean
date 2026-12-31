import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ}
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {g : Fin d → V}
variable (hg : IsFreeProPBasis p V d g)
include hg

theorem theta_mul_theta_inv (v : V) : binomialAbelianization hg v * binomialAbelianization hg v⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem foxDerivative_inv (v : V) (i : Fin d) :
    padicFoxDerivative hg v⁻¹ i = -(binomialAbelianization hg v⁻¹ * padicFoxDerivative hg v i) := by
  have h := padicFoxDerivative_crossed hg v⁻¹ v i
  rw [inv_mul_cancel, padicFoxDerivative_one] at h
  simp only [Pi.zero_apply] at h
  linear_combination -h

theorem foxDerivative_commutator₃ (a b : V) (i : Fin d) :
    padicFoxDerivative hg (a * b * a⁻¹ * b⁻¹) i =
      (1 - binomialAbelianization hg b) * padicFoxDerivative hg a i + (binomialAbelianization hg a - 1) * padicFoxDerivative hg b i := by
  have ha := theta_mul_theta_inv hg a
  have hb := theta_mul_theta_inv hg b
  rw [padicFoxDerivative_crossed, padicFoxDerivative_crossed, padicFoxDerivative_crossed, foxDerivative_inv, foxDerivative_inv]
  simp only [map_mul]
  linear_combination (-(binomialAbelianization hg b) * padicFoxDerivative hg a i -
    padicFoxDerivative hg b i * binomialAbelianization hg b * binomialAbelianization hg b⁻¹) * ha - padicFoxDerivative hg b i * hb

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
