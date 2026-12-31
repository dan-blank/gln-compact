import GaussianModel.SteinbergRankThree.Frobenius.Radius.VanishingOrder
import GaussianModel.SteinbergRankThree.GaussPoints.CellLists.Defs
import GaussianModel.SteinbergRankThree.GaussPoints.CellLists.RadiusBounds
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.CommutingPlaces

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Gauss Hodge
open scoped MatrixGroups
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Gauss.Place W σ}
  {𝓢 : Setting 𝓜 x} {ζ : 𝓢.B.Pt} {η : Valuation 𝓜.classes x.toPrime} {M : ℕ}

variable (𝓢 ζ) in
def Away : Prop := ∀ g : G, x.s.slAt g = 1 → ∀ ⦃ι : Type⦄ [Finite ι] (A B : 𝓢.F.Sub ι),
  exc (ζ.x (𝓢.ρ.toAction (G.toGt g) A)) (ζ.x (𝓢.ρ.toAction (G.toGt g) B)) = exc (ζ.x A) (ζ.x B)

end
end SteinbergRankThree.Frobenius.Radius
