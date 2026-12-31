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

variable (U : C ⥤ Spaces R) [U.Additive] (N : GrMod 𝒜 C) (F : 𝔸.Mod R)

variable {U N F}

variable [PreservesFiniteLimits U] [PreservesFiniteColimits U]

variable [SemiLength C] {τ : Stability (𝔸.Mod R)} (E : Explicit τ)

abbrev bundle {w : ℕ → ℝ≥0} (M : ℕ → GrMod 𝒜 C) (h : ∀ a, isBdd (hyperfilter ℕ) (fun i => Scaled (w i) C) fun i => (M i).obj a) : GrMod 𝒜 (Family C w) where
  obj a := ⟨_, h a⟩
  act a b := .mk' (fun x => BddFamily.homMk fun i => (M i).act a b x) fun _ _ => BddFamily.hom_ext fun i => ((M i).act a b).map_add ..
  act_of_ne m n := BddFamily.hom_ext fun i => (M i).act_of_ne m n
  act_one a := BddFamily.hom_ext fun i => (M i).act_one a
  act_mul c y m n := BddFamily.hom_ext fun i => (M i).act_mul c y m n

end FormsAsCovers.GenericFibreTheory.Bands
