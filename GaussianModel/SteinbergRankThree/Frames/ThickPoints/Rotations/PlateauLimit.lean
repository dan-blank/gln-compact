import GaussianModel.SteinbergRankThree.Frames.JetShadows.CellDependence
import GaussianModel.MaassForms.Adelic.Measure.FundamentalDomain
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.PlateauDecomposition

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {G : HaarGroup} {t ε : ℝ} {E E' : Profile G}

namespace Surface.Var

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {Y A : Ω.Sub Unit}

noncomputable def weight (t : ℝ) (Y A : Ω.Sub Unit) : ℝ := limUnder (plateau G t) (v.acts · Y A)

end Surface.Var
end SteinbergRankThree
