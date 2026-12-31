import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.Places
import AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusAscent
import AnabelianGeometry.Foundations.FieldTheory.Subfields.AlgebraicMonotone
import AnabelianGeometry.Foundations.Curves.ProLTower.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace PlaceBelowLevel

variable {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A] {l : ℕ}

local instance instAlgT : Algebra k (TT k A F l) := towerConstAlgebra l

local instance instTowT : IsScalarTower k F (TT k A F l) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end PlaceBelowLevel

end PadicSections.G.Mv
