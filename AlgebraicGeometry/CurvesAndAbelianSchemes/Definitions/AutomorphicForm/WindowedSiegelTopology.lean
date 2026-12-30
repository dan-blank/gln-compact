import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.WindowedSiegelSet

open IsDedekindDomain NumberField MeasureTheory Matrix

noncomputable section

namespace AutomorphicForm

namespace AdelicSiegelSet

variable (F : Type) [Field F] [NumberField F]

section Continuity

variable {K : Type*} [NormedField K]

theorem continuous_entry (i j : Fin 2) :
    Continuous fun g : GL (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) i j :=
  Units.continuous_val.matrix_elem i j

end Continuity

end AdelicSiegelSet

end AutomorphicForm

end
