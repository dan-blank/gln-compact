import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.DigitsAndCells

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def latticeResidues (n : ℕ) (x : Lat p ι) : ι → Fin (p ^ n) := fun i => ⟨padicDigits n (x i), padicDigits_lt n (x i)⟩

theorem latticeReduction_eq_iff (n : ℕ) (x y : Lat p ι) :
    latticeResidues n x = latticeResidues n y ↔ ∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p n := by
  simp only [funext_iff, Fin.ext_iff, latticeResidues]
  exact forall_congr' fun i => padicDigits_eq_iff n _ _

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
