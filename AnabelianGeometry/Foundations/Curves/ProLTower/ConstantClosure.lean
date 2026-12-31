import Mathlib
import AnabelianGeometry.Foundations.Curves.ProLTower.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace ConstantClosureFixed

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def cl (F₀ : Subfield F) (C : Finset k) : Subfield F :=
  Subfield.closure ((algebraMap k F) '' (C : Set k) ∪ (F₀ : Set F))

end ConstantClosureFixed

end PadicSections.G.Mv
