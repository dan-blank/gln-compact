import GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.CentralFrobenius
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.Chamber

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Fibre
open scoped ENNReal NNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {𝓢 : Setting 𝓜 x}
  {O : Set G} {A : 𝓢.F.Sub Unit} {z : Share 𝓢} {φ : x.pairs} {g : G} {δ : ℝ}

def Agree (z : Share 𝓢) (A A' : 𝓢.F.Sub Unit) : Prop :=
  ∀ ε > 0, ∀ᶠ w in 𝓝 z, ∀ y, x.Fixes y → share 𝓢 y = w → dist ((𝓢.cm y).x A) ((𝓢.cm y).x A') ≤ ε

theorem Agree.trans {A' A''} (h : Agree z A A') (k : Agree z A' A'') : Agree z A A'' := fun ε e => by
  filter_upwards [h _ (half_pos e), k _ (half_pos e)] with w a b y f e
  grw [dist_triangle, a y f e, b y f e, add_halves]

variable (m : z ∈ limits x.s x.𝒟.emb O (share 𝓢))
include m

end SteinbergRankThree.Gauss.Parabolic
