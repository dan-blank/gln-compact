import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.Functionals
import GaussianModel.SteinbergRankThree.Labels.Leaves.HermiteGrid

noncomputable section

namespace SteinbergRankThree.Rotations
open Maass Half Lam Filter Set IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {𝕜 : Coef} {p w : Hs} {ρ n j J : ℕ} {η s t : ℝ} {q : Quad}

def linForm (j : ℕ) (w : Hs) : Cl := coord w (0 : Fin 2) + j * coord w (1 : Fin 2)

@[fun_prop] theorem isFn_linForm : IsFn 𝕜 (linForm j) := by unfold linForm; is_fn

end SteinbergRankThree.Rotations
