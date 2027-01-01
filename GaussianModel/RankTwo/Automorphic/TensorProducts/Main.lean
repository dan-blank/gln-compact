import GaussianModel.RankTwo.Automorphic.HeckeCharacters.Main
import GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension
import GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes
import GaussianModel.RankTwo.BaseField.RayClass.LargerCovers
import GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.OpenSubgroup
import GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs
import GaussianModel.RankTwo.Automorphic.Covers.Curve.SymmetricPowers
import GaussianModel.RankTwo.Automorphic.TensorProducts.Irreducible

namespace Automorphic
open Filter Finset RankTwoForms.Statement
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]

theorem isChar_prod {ι : Type} {d : ι → ℕ} {χ : ι → G → ℂ} (h : ∀ i, IsChar (d i) (χ i)) (S : Finset ι) : IsChar (∏ i ∈ S, d i) (∏ i ∈ S, χ i) := by
  induction S using cons_induction with
  | empty => exact isChar_one
  | cons i S _ k => simpa only [prod_cons] using (h i).mul k

variable [HasUnitarity] [HasStandard] [HasSaving] [HasFourth] [Known.RankinSelberg]

end Automorphic
