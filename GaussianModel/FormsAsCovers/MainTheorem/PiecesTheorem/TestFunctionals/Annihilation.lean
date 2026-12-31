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

theorem unity_comp (x : K.ord a ≤ K.ord b) (y : K.ord b ≤ K.ord c) : ⇑(unity K V a c) = unity K V b c ∘ unity K V a b := by
  rw [unity, ← sub_add_sub_cancel c b a, K.form_add (by simpa using y) (by simpa using x)]
  exact funext fun v => congr($(act_comp V (a := a) (b := b) (K.form (b - a)).mem c (K.form (c - b)).x) v)

theorem Opens.add (x : Opens K V g) (y : Opens K V g') (nef : g ∈ K.nef) (p : 0 ≤ K.ord g) (q : 0 ≤ K.ord g') : Opens K V (g + g') := fun a m => by
  rw [← add_assoc, unity_comp (b := a + g) (by simpa using p) (by simpa using q)]; exact (y _ (add_mem m nef)).comp (x a m)

end FormsAsCovers.Summit.Generic
