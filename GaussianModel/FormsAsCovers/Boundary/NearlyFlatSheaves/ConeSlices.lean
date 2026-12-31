import GaussianModel.FormsAsCovers.Bounds.BandSheaves.Defs
import GaussianModel.Ramanujan.Stability.Heart

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits Real RamanujanBound MeasureTheory
open Stability (arch)
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {σ : Stability D} {cn : D → D} {A B C N X : D} {θ κ : ℝ}

theorem abs_cos_eq {x : ℝ} (h : |x| ≤ π) : |cos x| = 2 * arch x - cos x := by
  obtain l | l := le_total |x| (π / 2)
  · rw [Stability.arch_of_le l, abs_of_nonneg (cos_nonneg_of_mem_Icc (abs_le.1 l))]; ring
  · rw [Stability.arch_of_ge l, abs_of_nonpos (cos_abs x ▸ cos_nonpos_of_pi_div_two_le_of_le l (by linarith [pi_pos]))]; ring

variable [IsTriangulated D]

end FormsAsCovers.Boundary.Flat
