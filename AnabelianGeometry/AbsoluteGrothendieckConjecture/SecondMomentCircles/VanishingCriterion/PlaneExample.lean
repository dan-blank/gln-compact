import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.DiagonalMaps

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def planeInclusion : C(Lat p (Fin 2), Lat p (Fin 3)) :=
  ⟨fun y => ![y 0, y 1, 0], continuous_pi fun i => by
    fin_cases i <;> simp <;> first | exact continuous_apply _ | exact continuous_const⟩

@[simp] theorem incl_0 (y : Lat p (Fin 2)) : planeInclusion y 0 = y 0 := rfl
@[simp] theorem incl_1 (y : Lat p (Fin 2)) : planeInclusion y 1 = y 1 := rfl
@[simp] theorem incl_2 (y : Lat p (Fin 2)) : planeInclusion y 2 = 0 := rfl

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
