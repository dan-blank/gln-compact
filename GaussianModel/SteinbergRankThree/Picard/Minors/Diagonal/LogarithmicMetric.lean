import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Germs
import GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LineDifferences
import GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.NefTwist

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Lam Function Filter Bundles.Flat
open Bundles (logGap logSpread graphsOf)
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {e : Edge ι}

@[simps] def proj (a : ι) : Bundles.Map (ι → Hs) (ι → Γ) (ι → G) Hs Γ G :=
  ⟨Pi.evalMonoidHom _ a, (· a), (· a), isFn_apply a, continuous_apply a, measurable_pi_apply a, fun _ _ => rfl, fun _ _ => rfl⟩

end SteinbergRankThree.Picard.Minors
