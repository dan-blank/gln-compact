import GaussianModel.FormsAsCovers.GenericFibre.RationalModel.Main
import GaussianModel.FormsAsCovers.GenericFibre.Descent.SuperadditiveLowerBound
import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.Main
import GaussianModel.Ramanujan.LengthCategory.CompleteLattice
import GaussianModel.Foundations.Flag.CompleteLattice

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Language.Model
open CategoryTheory.Limits hiding span
open CategoryTheory RamanujanBound RamanujanBound.OfObject GaussianFoundations FormsAsCovers.Tuples FormsAsCovers.GenericFibreTheory FormsAsCovers.GenericFibreTheory.Rational
open NullSerreQuotient (Q out)
attribute [local instance] Abelian.hasFiniteBiproducts

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] (𝒜 : G → S) [GradedRing 𝒜] {J : Type} [Fintype J] (d : J → G)

section
variable (C : Type*) [Category C] [Abelian C]

abbrev total : GrMod 𝒜 C ⥤ C where
  obj M := ⨁ fun a => M.obj (d a)
  map f := biproduct.map fun _ => f.app _

instance : (total 𝒜 d C).Additive where

variable {𝒜 C} in
def letter (M : GrMod 𝒜 C) (x : J × J × B) : (total 𝒜 d C).obj M ⟶ (total 𝒜 d C).obj M :=
  biproduct.π _ x.1 ≫ M.act _ _ x.2.2 ≫ biproduct.ι (fun a => M.obj (d a)) x.2.1

variable {𝒜 C} in
@[reassoc] theorem map_letter {M N : GrMod 𝒜 C} (f : M ⟶ N) (x) : (total 𝒜 d C).map f ≫ letter d N x = letter d M x ≫ (total 𝒜 d C).map f := by
  simp [letter, reassoc_of% f.comm]

variable [Length C]

instance : (total 𝒜 d C).PreservesHomology := Functor.preservesHomology_of_map_exact _ fun T h => (exact_iff_len _).2 <| by
  change len (⨁ fun a => T.X₂.obj (d a)) = RamanujanBound.rank (biproduct.map fun a => T.f.app (d a)) + RamanujanBound.rank (biproduct.map fun a => T.g.app (d a))
  rw [len_biproduct, rank_biproduct_map, rank_biproduct_map, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => len_of_exact ((GrMod.exact_iff _).1 h (d a))

instance : PreservesFiniteLimits (total 𝒜 d C) := Functor.preservesFiniteLimits_of_preservesHomology _
instance : PreservesFiniteColimits (total 𝒜 d C) := Functor.preservesFiniteColimits_of_preservesHomology _
instance : Scales (ofRows 𝒜 d C ⋙ total 𝒜 d C) 1 := ⟨fun _ => (len_biproduct _).trans (one_mul _).symm⟩

variable {𝒜 C d}

def under (M : Modules 𝒜 d C) : GrMod 𝒜 C := (ofRows 𝒜 d C).obj (out M)

variable [CauchyComplete C]

end

end FormsAsCovers.Language.Model
