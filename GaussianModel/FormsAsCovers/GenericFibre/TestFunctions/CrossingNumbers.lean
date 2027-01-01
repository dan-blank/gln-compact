import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.NearlyExactCohomology
import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.Defs
import GaussianModel.FormsAsCovers.GenericFibre.Band.OrdinaryCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits Filter Topology Finset RamanujanBound Rational Bands
open FormsAsCovers.Shear.Good (Short)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {g : G}
  {C : Type*} [Category C] [Abelian C] {T : Set G} {M N X Y : GrMod 𝒜 C} {b m n : ℕ} {L : ℝ} {t : GrMod 𝒜 C → ℝ}

attribute [local instance] Abelian.hasFiniteBiproducts

variable (T N) in
inductive Twisted : GrMod 𝒜 C → Prop
  | self : Twisted N
  | twist {M a} : Twisted M → a ∈ T → Twisted (M.twist a)

variable (T N) in
inductive Copies : ℕ → GrMod 𝒜 C → Prop
  | zero {M : GrMod 𝒜 C} : IsZero M → Copies 0 M
  | one {M : GrMod 𝒜 C} : Twisted T N M → Copies 1 M
  | sum {m n : ℕ} {X Y : GrMod 𝒜 C} : Copies m X → Copies n Y → Copies (m + n) (X ⊞ Y)
  | iso {n : ℕ} {X Y : GrMod 𝒜 C} : Copies n X → (Y ≅ X) → Copies n Y

variable [SemiLength C] {R : Type} [Ring R] [BigLength R] {U : C ⥤ ModuleCat.{0} R} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (hU : ∀ X, elen (U.obj X) = .ofReal (len X))
include hU

omit hU

end FormsAsCovers.GenericFibreTheory.Test
