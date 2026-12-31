import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.SharpIdeal
import GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.BlockRanks
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.NearlyConstant
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.TermOrders
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.Embeddings
import GaussianModel.SteinbergRankThree.GaussPoints.CellLists.Main

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes Fibre
open scoped NNReal ENNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws} {k : Kernel R}
  {x : Place W σ} (𝓢 : Setting 𝓜 x)

structure Simple (𝒜 : Accuracy R) (k : Kernel R) (C : ℝ≥0) (b : Letters 𝓢.F) (V : Set 𝔾) (e : 𝓢.B.Arc → ℝ≥0∞) (t : ℝ) (y : 𝓢.B.Rat) : Prop where
  upper (y' : 𝓢.B.Rat) (w) : 𝒜.Holds (fun X => exc (y'.x (𝓢.old X)) (y.x (𝓢.old X))) → 𝒜.Holds (path 𝓢 w y).gap →
    w.ord (k.a / 10) (𝓢.old k.B) (y'.x (𝓢.old k.B)) ≠ 0 → e w ≤ C * w.ord (k.a / 5) (𝓢.old k.B) (y'.x (𝓢.old k.B))
  lower : ∃ Δ : Cell 𝓢.F, Δ.Valid 𝓢.V.toPolarised ∧ Δ.letters ≤ b ∧ (∀ χ : Profile 𝔾, tsupport χ ⊆ V → (∀ u, χ u ≤ 1) → Δ.Vanishes 𝓢.v (t • χ)) ∧
    ∀ (z : 𝓢.B.Pt) (y' : z.fibre.Rat) (w : z.fibre.Arc), 𝒜.Holds (fun X => exc (z.j (y.x (𝓢.old X))) (y'.x (𝓢.old X))) →
      𝒜.Holds (path 𝓢 w.down y).gap → Δ.order y' w ≤ e w.down

namespace Sharp
variable (s : Sharp k)

def range : Set G := G.toGt ⁻¹' tsupport s.Ψ

variable (sep : 𝓜.Separated)
include sep

end Sharp

end SteinbergRankThree.Gauss.Count
