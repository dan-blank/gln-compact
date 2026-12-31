import GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

noncomputable section
namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω)

structure Sheaf (Y : Ω.Sub Unit) : Prop where
  field : V.field Y
  finite : Y ≠ ⊤ → V.Finite (sys ⊤ Y)

def poles (Y : Ω.Sub Unit) : V.Cl := V.chern (sys ⊤ Y)

variable {V} (ξ : V.Cl)

end SteinbergRankThree.Hodge.Variety
