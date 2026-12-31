import Mathlib

namespace PadicSections
namespace G.SL2CongruenceUnipotents
open Matrix

variable (A : Type) [CommRing A]

def gam (I : Ideal A) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) A) :=
  (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker

def unip (q : Ideal A) : Set (Matrix.SpecialLinearGroup (Fin 2) A) :=
  {g | ∃ b ∈ q, (g : Matrix (Fin 2) (Fin 2) A) = !![1, b; 0, 1]} ∪
  {g | ∃ b ∈ q, (g : Matrix (Fin 2) (Fin 2) A) = !![1, 0; b, 1]}

def elem (q : Ideal A) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) A) := Subgroup.closure (unip A q)

end G.SL2CongruenceUnipotents

end PadicSections
