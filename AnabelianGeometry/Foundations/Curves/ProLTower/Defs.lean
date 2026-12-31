import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

section D

variable {K k F A : Type} [Field K] [Field k] [Algebra K k] [Field F] [Algebra k F] [Field A] [Algebra F A]

abbrev towerConstAlgebra (l : ℕ) : Algebra k (TT k A F l) :=
  ((algebraMap F (TT k A F l)).comp (algebraMap k F)).toAlgebra

end D

end PadicSections.G.Mv
