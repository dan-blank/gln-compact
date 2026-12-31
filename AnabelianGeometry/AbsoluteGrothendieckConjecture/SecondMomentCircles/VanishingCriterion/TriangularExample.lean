import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.PlaneExample

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def triangularEigenformMap (v v' t : ℤ_[p]) : Module.End ℤ_[p] (Lat p (Fin 2)) where
  toFun x := ![v' * x 0, t * x 0 + v * x 1]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

@[simp] theorem triangularEigenformMap_apply_zero (v v' t : ℤ_[p]) (x : Lat p (Fin 2)) : triangularEigenformMap v v' t x 0 = v' * x 0 := rfl
@[simp] theorem T_1 (v v' t : ℤ_[p]) (x : Lat p (Fin 2)) :
    triangularEigenformMap v v' t x 1 = t * x 0 + v * x 1 := rfl

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
