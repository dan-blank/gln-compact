import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.PartialMaps
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AwayFromInfinity

noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory RamanujanBound RamanujanBound.Axes
open Grand.Limit (Divisors IsConvex units)
variable {P : Type}

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [Ring R]
  (K : Tests.Cox 𝔸 P) (V : GrMod 𝒜 (ModuleCat.{0} R))

def unity (a b : G) := V.act a b (K.form (b - a)).x

def Opens (g : G) : Prop := ∀ a ∈ K.nef, Function.Bijective (unity K V a (a + g))

variable {K V} {a b c g g' : G}

end FormsAsCovers.Summit.Generic
