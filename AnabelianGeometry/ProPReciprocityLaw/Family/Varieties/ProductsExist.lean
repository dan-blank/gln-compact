import AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Products
import AnabelianGeometry.ProPReciprocityLaw.Count.Reduction


noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open ProP.Count

theorem productsExist {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) : ProductsExist ι :=
  fun _ _ A B hA hB kA kB => ⟨_, prod A B, ⟨product A B⟩, (isVarietyOver_prod_iff hA.1 hB.1).2 ⟨hA, hB⟩,
    hasGoodReduction_prod hA.1 hB.1 kA kB⟩

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties
