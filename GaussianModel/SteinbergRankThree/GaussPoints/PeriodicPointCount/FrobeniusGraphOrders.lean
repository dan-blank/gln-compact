import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.FrobeniusOnArcs
import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.NearlyConstantFactor

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws} {k : Kernel R} {ε : ℝ}

def Path.share (π : Path 𝓜) (D A : 𝓜.Fn.Sub Unit) (θ : ℝ) : ℝ := excMod θ (π.x D) (π.x A)

namespace Kernel.Diagonal
variable (d : k.Diagonal ε)

def A : 𝓜.Fn.Sub Unit := d.T.K 𝓜.v.pt d.α

def ρ : ℝ := d.T.unit * d.α.area

theorem pos : 0 < d.ρ := mul_pos d.T.unit_pos (Divisor.area_pos.2 d.ne_zero)

end Kernel.Diagonal

end SteinbergRankThree.Gauss.Count
