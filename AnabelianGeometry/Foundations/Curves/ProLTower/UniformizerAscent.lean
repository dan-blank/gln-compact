import Mathlib
import AnabelianGeometry.Foundations.Curves.ProLTower.PlaceBelow

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace UniformizerAscent

open PlaceBelowLevel

variable {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A] {l : ℕ}

local instance instAlgT' : Algebra k (TT k A F l) := towerConstAlgebra l

local instance instTowT' : IsScalarTower k F (TT k A F l) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end UniformizerAscent

end PadicSections.G.Mv
