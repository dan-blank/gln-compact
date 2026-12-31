import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G.GradedPolynomialSubring

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (E1 : IntermediateField F Ω)

def PS {r : ℕ} (ye : Fin (r + 1) → E1) : Subalgebra F E1[X] :=
  Algebra.adjoin F (Set.range fun i => C (ye i) * X)

end PadicSections.G.GradedPolynomialSubring
