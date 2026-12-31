import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.UltrapowerDensity
import GaussianModel.FormsAsCovers.Sheaf.RationalSheaves
import GaussianModel.FormsAsCovers.Sheaf.FreeMatrices

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits RamanujanBound FormsAsCovers.Sheaf
open scoped RamanujanBound.Freyd

variable {P : Type*} [Category.{0} P]

variable [Preadditive P]

variable [HasFiniteBiproducts P] {C : Type*} [Category C] [Abelian C] [SemiLength C] (Γ : P ⥤ C) [Γ.Additive]

instance [Linear ℚ P] : Linear ℚ (Formulas Γ) := inferInstanceAs (Linear ℚ (Formula P))

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] (𝒜 : G → σ) [GradedRing 𝒜]

variable {𝒜} in
theorem smul_mem [Algebra ℚ B] {g x} (c : ℚ) (m : x ∈ 𝒜 g) : c • x ∈ 𝒜 g := by
  rw [← DirectSum.decompose_of_mem_same 𝒜 m, ← GradedRing.proj_apply, ← map_rat_smul]; exact SetLike.coe_mem _

instance [Algebra ℚ B] : Linear ℚ (Sheaf.Free 𝒜) where
  homModule V W :=
    letI : SMul ℚ (V ⟶ W) := ⟨fun c f => ⟨c • Sheaf.Free.mat f, fun j i => smul_mem c (f.2 j i)⟩⟩
    Subtype.val_injective.module ℚ (M₂ := V ⟶ W) (V.maps W).subtype fun _ _ => rfl
  smul_comp _ _ _ c f g := Subtype.ext (Matrix.mul_smul (Sheaf.Free.mat g) c (Sheaf.Free.mat f))
  comp_smul _ _ _ f c g := Subtype.ext (Matrix.smul_mul c (Sheaf.Free.mat g) (Sheaf.Free.mat f))

end FormsAsCovers.GenericFibreTheory.Rational
