import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.LowPart
import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Defs
import GaussianModel.AllRanks.Complexes.FiniteComplexCubes

noncomputable section
namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Descent Grand Grand.GradedComplexes ZeroObject
open scoped ModuleCat.Algebra

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜']
  {r r' e b : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'} {R : Type} [Ring R] [BigLength R] {c C : ℝ}

variable [Algebra ℚ R] {x y : Unit → Subring.center B} {g : G}

variable (𝔸) in
def Whole (M : GradedModule₂ 𝒜 R) : Prop := IsFinite M ∧ ∀ a : ℤ, 0 ≤ a → IsIso ((𝔸.toH₀ R (a • 𝔸.h)).app M)

end FormsAsCovers.Blur.Letters
