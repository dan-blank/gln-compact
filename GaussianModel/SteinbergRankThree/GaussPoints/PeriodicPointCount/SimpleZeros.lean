import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.Arcs

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes
open scoped NNReal ENNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws} {k : Kernel R}
  {x : Place W σ} (𝓢 : Setting 𝓜 x)

def plain (A : 𝓜.Fn.Sub Unit) : Letters 𝓢.F := .single (sys ⊤ (𝓢.old A)) 1

end SteinbergRankThree.Gauss.Count
