import ArtinConjecture.SolubleLayers.Lagrangians.Heisenberg
noncomputable section
namespace ArtinSoluble.T.Weil
open Finset TensorProduct
open scoped Classical
variable {R G Ω Ω' : Type} [CommRing R] [Group G] [AddCommGroup Ω] [Module R Ω] [AddCommGroup Ω'] [Module R Ω']
  {S : Representation R G Ω} {S' : Representation R G Ω'} {a : G → Ω} {b : G → Ω'}

def Cocycle (S : Representation R G Ω) (a : G → Ω) : Prop := ∀ s t, a (s * t) = a s + S s (a t)
lemma Cocycle.one (h : Cocycle S a) : a 1 = 0 := by simpa using h 1 1
lemma Cocycle.act (h : Cocycle S a) (s t : G) : S s (a t) = a (s * t) - a s := by simp [h s t]
def IsReps {X ι : Type} [MulAction G X] (γ : G) (r : ι → X) : Prop := ∀ x, ∃! i, ∃ j : ℤ, γ ^ j • r i = x
end ArtinSoluble.T.Weil
