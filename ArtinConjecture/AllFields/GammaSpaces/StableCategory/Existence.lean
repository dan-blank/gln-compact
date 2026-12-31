import ArtinConjecture.AllFields.GammaSpaces.StableCategory.Main
import ArtinConjecture.AllFields.GammaSpaces.StableCategory.Defs
import ArtinConjecture.AllFields.GammaSpaces.Products.StableCategory
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable (p : ℕ) [Fact p.Prime] (I : Type) [SmallCategory I]

theorem nonempty_stab : Nonempty (Stab p I) := StableCategory.nonempty_stab p I

variable {p I}

theorem Stab.family (S : Stab p I) {J : Type} (A : J → S.T) (n : ℤ) (h : ∀ j, (S.ch.obj (A j)).IsLE n) :
    HasProduct A ∧ PreservesLimit (Discrete.functor A) S.ch := Prods.family S inferInstance inferInstance A n h

end ArtinAllFields.GammaSpaceModel
