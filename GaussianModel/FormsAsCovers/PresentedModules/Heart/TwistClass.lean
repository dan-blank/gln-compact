import GaussianModel.FormsAsCovers.PresentedModules.Heart.StabilityCondition
import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.HeartCrossingNumbers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language
open CategoryTheory Limits Real Filter Topology Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Descent GenericFibreTheory.Rational GenericFibreTheory.Test
open FormsAsCovers.Hall.Angles.Ordinary (Coeffs idealBound)
open FormsAsCovers.Hall.Angles.Regular (Divisible speed)
open FormsAsCovers.Shear (tw twAdd twZero)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] (d : Divisible 𝔸) {t : 𝔸.Mod R → ℝ}

theorem hl_apply_twist_eq (V : Ordinary 𝒜) (X : 𝔸.Mod R) (a j) : (V.apply ((tw 𝔸 R a).obj X)).obj.hl 0 j = (V.apply X).obj.hl a j := by
  obtain ⟨e⟩ := V.apply_twist (X := (tw 𝔸 R a).obj X) a ((Model.twist a).on X.obj.complexIso)
  obtain ⟨f⟩ := V.apply_twist (X := X) 0 (((𝔸.twistZero R).app _).symm ≪≫ (Model.twist 0).on X.obj.complexIso)
  rw [Large.cohomologyLength_congr₂ (e ≪≫ ((𝔸.twistQ R a).app _).symm), Large.cohomologyLength_congr₂ (f ≪≫ ((𝔸.twistQ R 0).app _).symm)]
  exact (cohomologyLength_twist₂ ..).trans (Eq.trans (by rw [zero_add, add_zero]) (cohomologyLength_twist₂ ..).symm)

def along (t : 𝔸.Mod R → ℝ) (X : 𝔸.Mod R) (a : ℚ≥0) : ℝ := t ((tw 𝔸 R (d.deg a)).obj X)

end FormsAsCovers.Language
