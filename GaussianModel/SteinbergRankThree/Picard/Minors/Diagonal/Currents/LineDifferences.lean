import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Germs
import GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.Main
import GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LineDifferences
import GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Building

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Lam Vertex Function Filter MvPolynomial
open Bundles (IsTrop IsVertical Alone fine)
open scoped NNReal

variable [Datum] {ι : Type} {F : Pt ι → ℝ} {v : Corner ι} {x y : Pt ι} {z : ι → Hs}

namespace Mesh

variable (M : Mesh ι)

def around (v : Corner ι) : Finset (Pt ι) := (M.finite v).toFinset

variable [Fintype ι]

end Mesh

variable [Fintype ι]

end SteinbergRankThree.Picard.Minors
