import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.CasimirCapelli

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Capelli Finset
open Newton (ac)

variable {n : ℕ}

section

variable {A : Type*} [Ring A] (W : Weyl n A) {x : A}

structure Apart (x : A) : Prop where
  z (a) : br x (W.z a) = 0
  d (a) : br x (W.d a) = 0
  ψ (a) : x * W.ψ a + W.ψ a * x = 0
  ι (a) : x * W.ι a + W.ι a * x = 0

def period : Fin n ⊕ Fin n → CoordinateIndex₂ n := Sum.elim .p .α

def down (a b : Fin n ⊕ Fin n) : A := W.z (period a) * W.ι b

variable {W} (h : Apart W x)
include h

end

open Newton

end FormsAsCovers.Summit.Tempered.Leaf
