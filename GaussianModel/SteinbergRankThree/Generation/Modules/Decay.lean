import GaussianModel.SteinbergRankThree.Generation.Modules.Layers
import GaussianModel.SteinbergRankThree.Generation.Modules.FailingTests
noncomputable section
namespace SteinbergRankThree.CoordinateGeneration.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology

variable {Ω N : Lin} [Tensor Ω] [Complete Ω] [Sited N] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {𝔽 : SubField Ω} {H : Set G} {A B α : Profile G} {c δ : ℝ} {m : ℕ}

namespace Twin
variable (t : Twin N 𝔽 v.field)

def size (p : Profile G × Frame Ω G P) (A : Profile G) : ℝ := exc (t.a (p.2.K v.pt A)) (t.b (p.2.K v.pt p.1))

variable [IsRich Ω] (h : IsCoordinates v 𝔽 H)
include h

end Twin
end SteinbergRankThree.CoordinateGeneration.Modules
