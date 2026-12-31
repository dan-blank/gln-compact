import Mathlib

open NumberField MeasureTheory Matrix

noncomputable section

namespace AutomorphicForm

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

abbrev AdelicGL2 : Type _ :=
  Matrix.GeneralLinearGroup (Fin 2) (AdeleRing R K)

variable (Z : Subgroup (AdeleRing R K)ˣ) (ξ : Z →* ℂˣ)

variable [MeasureSpace (AdelicGL2 R K)] (D : Set (AdelicGL2 R K))

end AutomorphicForm

end
