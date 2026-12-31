import GaussianModel.FormsAsCovers.Boundary.FormalLimit.Defs
import GaussianModel.Ramanujan.Stability.Milnor
import GaussianModel.Ramanujan.Module.Large.Sums

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Tower
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit FormsAsCovers.Boundary.Big
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp)
open CochainComplex (mappingCone)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {C C' : Type*} [Category C] [Abelian C] [Category C'] [Abelian C'] (y : Form 𝒜)

abbrev twistOn (g : G) : CochainComplex (GrMod 𝒜 C) ℤ ⥤ CochainComplex (GrMod 𝒜 C) ℤ := (GrMod.twistF 𝒜 C g).mapHomologicalComplex _

abbrev timesOn (K : CochainComplex (GrMod 𝒜 C) ℤ) : K ⟶ (twistOn y.g).obj K := ((toTwistF 𝒜 C y.cen y.g).mapHomologicalComplex _).app K

theorem timesOn_comm {K L : CochainComplex (GrMod 𝒜 C) ℤ} (f : K ⟶ L) : timesOn y K ≫ (twistOn y.g).map f = f ≫ timesOn y L :=
  (((toTwistF 𝒜 C y.cen y.g).mapHomologicalComplex _).naturality f).symm

@[simps] def formConeFunctor : CochainComplex (GrMod 𝒜 C) ℤ ⥤ CochainComplex (GrMod 𝒜 C) ℤ where
  obj K := mappingCone (timesOn y K)
  map f := mappingCone.map _ _ _ _ (timesOn_comm y f)
  map_id _ := mappingCone.map_id _
  map_comp f g := mappingCone.map_comp _ _ _ _ _ (timesOn_comm y f) _ _ (timesOn_comm y g)

instance : (formConeFunctor (C := C) y).Additive where
  map_add := HomologicalComplex.hom_ext _ _ fun n => by simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map]

variable {R : Type} [Ring R] [BigLength R] {K : ℕ → GradedComplex 𝒜 R} (f : ∀ k, K k ⟶ K (k + 1))

end FormsAsCovers.Boundary.Tower
