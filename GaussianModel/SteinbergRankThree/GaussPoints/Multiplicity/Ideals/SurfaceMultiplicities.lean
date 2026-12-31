import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Main
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LoomisWhitney.SubexponentialGrowth
import GaussianModel.SteinbergRankThree.GaussPoints.Uniqueness.LocalCells

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Gauss

variable {F : Lin} [Tensor F] [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var) [v.Pointed]

theorem whole (top : v.field = ⊤) : Whole v.variety := ⟨top, dense_finite_top top, fun o => v.slow (top ▸ o)⟩

end SteinbergRankThree.Surface.Var
