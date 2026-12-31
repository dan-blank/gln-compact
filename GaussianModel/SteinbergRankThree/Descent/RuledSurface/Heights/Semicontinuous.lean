import GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main
import GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Boxes.FineLineBundles

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety

def Hodge.Variety.Semicontinuous {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Hodge.Variety Ω} (ξ : V.Cl) : Prop := ∀ ⦃X ε⦄, V.Finite X → 0 < ε →
  ∃ δ > 0, ∀ Y, V.Finite Y → Sys.Covers V.const δ Y X → Sys.Covers V.const δ X Y → ξ ⬝ V.cls X ≤ ξ ⬝ V.cls Y + ε

end SteinbergRankThree
