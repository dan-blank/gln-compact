import GaussianModel.FormsAsCovers.GenericFibre.Band.OrdinaryCohomology
import GaussianModel.FormsAsCovers.GenericFibre.Band.UltrapowerLimit
import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Bands
open CategoryTheory Limits Filter Topology RamanujanBound RamanujanBound.Axes Rational Functor
open NullSerreQuotient (Q)
open GrMod (mapCoefficientsFunctor)
open scoped NNReal


variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {C : Type*} [Category C] [Abelian C] {Up : Set G} {V : Ordinary 𝒜}

def Keeps (Up : Set G) (V : Ordinary 𝒜) : Prop := ∀ x ∈ V, ∀ a ∈ Up, (∀ i, a + (x.left.X i).g ∈ Up) ∧ ∀ i, a + (x.right.X i).g ∈ Up

end FormsAsCovers.GenericFibreTheory.Bands
