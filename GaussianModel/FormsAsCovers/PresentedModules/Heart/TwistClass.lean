import GaussianModel.FormsAsCovers.PresentedModules.Heart.StabilityCondition
import GaussianModel.FormsAsCovers.PresentedModules.Heart.ConvolutionInverse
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

namespace Angles
variable {d} (Λ : Angles d) {θ : ℝ} (m : |θ| < π / 2)

variable [Module ℝ G]

theorem regular {A : Rich 𝔸} (Λ : Angles A.divisible) (b : ℕ) : ∀ᶠ q : ℚ in 𝓝 0, ∀ (p : (0 : ℝ) < q) c X, (Λ.τ c).Between (θ - 1) (θ + 1) X →
    ∀ a : ℤ, |a| ≤ b → koszulHomologyLength (A.axes p) 0 ((Λ.explicit c m).limit.obj X) a = 0 := by
  have small (n : ℤ) : ∀ᶠ q : ℚ in 𝓝 0, speed r (idealBound r) * |((n * q : ℚ) : ℝ)| < 1 / 2 :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const one_half_pos
  filter_upwards [(Icc (-(b + r + 5) : ℤ) (b + r + 5)).eventually_all.2 fun n _ => small n] with q small p c X h a l
  refine limit_regular_of_inHeart (A.noZero p) _ fun n k => ?_
  have small := small n (by grind); have h := (Λ.turns c (n * q)).between h; have := pi_gt_three
  rw [show deg (A.axes p) 0 n = A.divisible.deg (n * q) by simp only [deg, Rich.axes_h, Rich.deg_eq]; push_cast; module]
  exact ⟨h.1.mono (by linarith), h.2.mono (by linarith)⟩

end Angles
end FormsAsCovers.Language
