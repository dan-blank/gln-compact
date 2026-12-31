import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.Defs
import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.CrossingNumbers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language
open CategoryTheory Limits RamanujanBound Finset GenericFibreTheory GenericFibreTheory.Test FormsAsCovers.Sheaf
open FormsAsCovers.Shear.Good (Short)
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {X Y Z X' Y' : C}

theorem abs_rank_le (f : X ⟶ Y) (f' : X' ⟶ Y') (α : X ⟶ X') (β : Y ⟶ Y') :
    |rank f - rank f'| ≤ isoError α + isoError β + rank (f ≫ β - α ≫ f') := by
  have := abs_le.1 (abs_rank_sub_le (f ≫ β) (α ≫ f'))
  rw [abs_le]
  constructor <;> linarith [isoError_eq α, isoError_eq β, rank_sylvester f β, rank_sylvester α f', rank_comp_le_left f β, rank_comp_le_right α f',
    rank_le_src α, rank_le_tgt α, rank_le_src β, rank_le_tgt β]

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {g : G}
  {𝓜 C : Type*} [Category 𝓜] [Abelian 𝓜] [Category C] [Abelian C] [SemiLength C] {b : ℕ} {M N : GrMod 𝒜 C} {η L : ℝ}

end FormsAsCovers.Language
