import GaussianModel.MaassForms.Variety.Degree.Family

namespace Maass.Varieties.Printed.Counting
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules Lin.Sub Filter Topology
noncomputable section

section World
variable {L : Lin} [World L] {κ : Type} [Finite κ] {A A' B N : L.Sub κ} {t : ℝ} {S : Set Site}

def move (t : ℝ) (A : L.Sub κ) : L.Sub κ := smoothing (2 * t) A t

theorem bdl_move_slope (t : ℝ) (A : L.Sub κ) : Bdl (move t A) := subbundle_smoothing ..
theorem move_eq (l : 0 ≤ t) (A : L.Sub κ) : ht (move t A) + t * dist (move t A) A = tiltHt t A := by
  refine le_antisymm (le_tiltHt fun X x => ?_) (tiltHt_le l (bdl_move_slope ..) A)
  have h := le_hp x (2 * t) A t
  rw [hp_eq, abs_of_nonneg (by positivity)] at h
  rw [dist_eq_two_mul_excess X, dist_eq_two_mul_excess (move ..), move]
  linarith

end World

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {N A N' A' : ∀ n, (Ω n).Sub Unit} {i : ι} {t ε : ℝ}

end
end Maass.Varieties.Printed.Counting
