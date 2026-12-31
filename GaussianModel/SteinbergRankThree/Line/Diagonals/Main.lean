import GaussianModel.MaassForms.Line.Values.Defs
import GaussianModel.SteinbergRankThree.Line.Diagonals.Crossings
import GaussianModel.SteinbergRankThree.Line.Defs
import GaussianModel.MaassForms.Descent.Defs
import GaussianModel.MaassForms.Descent.Separation.AsymptoticPoints
import GaussianModel.MaassForms.Descent.Separation.FixedPoints

namespace SteinbergRankThree.Line
open GaussianFoundations Maass Maass.Line.Diagonals SteinbergRankThree.Line.Embedding Descent Diagonals
variable {K : Type} [Field K] [NumberField K] {v : Ideles.Place K} {σ : Scale} {m : σ → ℤ} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] (F : Embedding v E)
  {k : Lin} [Tensor k] [Complete k] [IsRich k] (𝒜 : Adic σ E k) (h : IsLevel v σ m)

instance : Lines := ⟨fun F _ _ _ _ 𝒜 _ h => ⟨_, isLine_line F 𝒜 h, isFull_line F 𝒜 h⟩⟩

variable {F 𝒜} {C : Curve k (Shift v) (Away v)}

end SteinbergRankThree.Line
