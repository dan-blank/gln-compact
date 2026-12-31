import GaussianModel.SteinbergRankThree.Automorphic.PrimeMeans

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset Real
open Automorphic (mem_primes pnorm_pos two_le_pnorm tendsto_pnorm)
variable {F : Type} [Field F] [NumberField F]

variable (F) in
def most : Filter (Place F) := .comk (fun s => HasMean (s.indicator 1) (0 : ℝ)) (hasMean_indicator_zero (by simp))
  (fun _ h _ l => h.of_norm_le (.of_forall fun v => by unfold Set.indicator; split_ifs <;> simp; tauto))
  fun _ a _ b => (add_zero (0 : ℝ) ▸ a.add b).of_norm_le (.of_forall fun v => by unfold Set.indicator; split_ifs <;> simp_all)

end SteinbergRankThree.Analysis.Image
