import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.HighTwistNarrow
import GaussianModel.FormsAsCovers.RankModules.Heart.StandardCondition
import GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.HilbertComplexes

noncomputable section
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes FormsAsCovers.Hall.Angles.Regular
open FormsAsCovers.Tests (Ample)

variable {G B S : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {g g' u : G} {M : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {θ : ℝ} (A : Ample 𝔸)

open FormsAsCovers.Shear FormsAsCovers.Labels

theorem exists_unit (r : ℕ) (K : ℝ) : ∃ a : ℚ, Narrow r K a ∧ (a : ℝ) < 1 / 4 / speed r K :=
  have _ := two_le_speed r K; exists_narrow r K (by positivity)

noncomputable def smallUnit (r : ℕ) (K : ℝ) : ℚ := (exists_unit r K).choose

end FormsAsCovers.GenericFibreTheory.Rational
