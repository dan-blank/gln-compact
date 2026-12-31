import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Cell
import GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle
import GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Convergence
import GaussianModel.SteinbergRankThree.Lamination.Cells.Defs
import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.NestedKernels
import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.Profile
import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Weight
import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.CellRank
import GaussianModel.SteinbergRankThree.Lamination.Cells.Frame

namespace SteinbergRankThree.Coordinates.Theta.Forms
open Filter Topology GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Half Lam MeasureTheory
open scoped Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V V' N : Set G} {δ η k w₀ w : ℝ} {z₀ : Hs} {P : Shape V δ}
  {M : Lam.Label K AffineLeaf Aff AffineTransversal} {T : Frame K 𝔾 Lam.Point}

structure Form (T : Frame K 𝔾 Lam.Point) (M : Cuts K AffineLeaf AffineTransversal) (𝒰 : M.Sub) (P : Shape V δ) (N : Set G) (z₀ : Hs) (η : ℝ) (A A' : Addr → ℝ) where
  code : 𝒰 →ₗ[(Bop K)ᵐᵒᵖ] Bop K
  const : K.Sub Unit
  on_const : On T.sitesᶜ const
  rk_le : T.unit * (η • P.α).area * rk const ≤ (1 + δ) * (cellUnit M P.Z₁ η * Coordinates.mass A)
  range_le (t) : (Bop.val (code t)).range ≤ T.space ⊓ const
  sites_subset : T.sites ⊆ M.sites
  code_left {y} {t t' : 𝒰} : Avoids M y → t' = M.left y t → code t' = y * code t
  mem_into {g z} {t : 𝒰} : g ∈ N → t.1 ∈ cell M (g • P.Z₂) z η A → t ∈ into code (T.K (place g z) (η • P.α))
  mem_cell {t : 𝒰} : t ∈ into code (T.K (point z₀) (η • P.α)) → t.1 ∈ cell M P.Z₁ z₀ η A'

end SteinbergRankThree.Coordinates.Theta.Forms
