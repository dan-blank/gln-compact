import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Jets
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.AlmostIdentityOperators
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.StageHypotheses
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.OreCondition
import GaussianModel.RankTwo.Foundations.Weights.DominatedConvergence
import GaussianModel.RankTwo.Foundations.Weights.Cells
import GaussianModel.RankTwo.Foundations.TypicalSequences.Basic

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit Stage
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep IsProj Small)
open Divisor (volume)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {X Λ : Type}

namespace Stages
variable (Z : Stages n K 𝒰 X Λ) (V : ValuedPow 𝒰 1 K) [IsScaled V] (v : Λ) {a b : I → X → Bop K}

abbrev point (j : ∀ i, Z.Idx v i) (i : I) : X := Z.pt v i (j i)

def mean : Weight (I → X) := (Weight.ulim 𝒰 (Z.mass v)).map (Z.point v)

instance : (Z.mean v).IsMean := inferInstanceAs (Weight.map ..).IsMean
instance (i) : Nonempty (Z.Idx v i) := (Z.mass v i).nonempty

end Stages
end SteinbergForms.Filling
