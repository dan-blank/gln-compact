import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.SpanningFunctions
import GaussianModel.SteinbergRankThree.Lamination.FrameRank.NeumannSeries

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Function Finset Filter Topology
open scoped NNReal

variable [Datum] {σ : Scale} {ι : Type} [Fintype ι] [DecidableEq ι] {𝕜 : Coef} {φ : ι → (ι → Hs) → Hs} {a : ι → ℕ} {b : ι} {l : List ι}
  {f : (ι → Hs) → Cl} {p : Hs} {t : ι → ℝ}

namespace Rooted

open Shear

variable (F : Rooted ι)

def pin (p : Hs) : ι → (ι → Hs) → Hs := fun b z => if b = F.root then p else z (F.up b)

end Rooted

end SteinbergRankThree.Lam
