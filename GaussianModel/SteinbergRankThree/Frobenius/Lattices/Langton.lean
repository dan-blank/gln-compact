import GaussianModel.SteinbergRankThree.Frobenius.Lattices.GaussPoints
import GaussianModel.RankTwo.Foundations.ValuedFields.Minimisers

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  (η : Valuation 𝒞 x)

structure Stable (A : 𝓕.Fn.Sub Unit) (F B : η.L.Mod Unit) (b κ e : ℝ) : Prop where
  deep (g) : gens (η.modAt g F) (η.modAt g (twist b B) ⊔ sub (η.embAt g A)) ≤ e
  gens_le (g Y) : κ * gens (η.modAt g B) (η.modAt g (Y ⊔ F) ⊔ sub (η.embAt g A)) ≤ gens B Y

end
end SteinbergRankThree.Frobenius.Valuation
