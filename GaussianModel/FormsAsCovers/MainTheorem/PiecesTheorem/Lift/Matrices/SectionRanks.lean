import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Bracket
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Constants.WildTensor

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Generic

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology GenericFibreTheory.Rational Robustness.Ranks
open Prime.Lift (FiniteLengthCat blur)
open scoped NNReal

attribute [local instance] Abelian.hasFiniteBiproducts

variable {G B S R ι α β : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
  {A : Rich 𝔸} [Ring R] [BigLength R] [Fintype α] [Fintype β]

theorem map_matrix {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] (F : C ⥤ D) [F.Additive] {X : α → C} {Y : β → C} (f : ∀ i j, X i ⟶ Y j) :
    (biproduct.matrix fun i j => F.map (f i j)) = (F.mapBiproduct X).inv ≫ F.map (biproduct.matrix f) ≫ (F.mapBiproduct Y).hom :=
  biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by
    simp [Functor.mapBiproduct_hom, Functor.mapBiproduct_inv, ← F.map_comp]
    erw [biproduct.lift_π]; simp [← F.map_comp]

end FormsAsCovers.Summit.Generic
