import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.CrossingNumbers
import GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.Main
import GaussianModel.FormsAsCovers.GenericFibre.Band.RegularModuleImage
import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.HeartExistence

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits Real Filter Topology Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Descent Rational Bands
open FormsAsCovers.Shear (InHeart tw)
open FormsAsCovers.Hall.Angles.Regular (Divisible eq_of_eval_intCast_eq)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {r' : ℕ} {𝔸 : Axes 𝒜 r}
  {𝔹 : Axes 𝒜 r'} {R : Type} [Ring R] [BigLength R] {d : Divisible 𝔸} {F X : 𝔸.Mod R} {c : ℝ}

theorem additive_chi (a : G) : TriAdditive fun X : 𝔸.Mod R => X.obj.chi a := by apply chi_additive

variable [Module ℝ G] [Algebra ℚ R] {A : Tests.Ample 𝔸} (H : Heart R d A)

end FormsAsCovers.GenericFibreTheory.Test
