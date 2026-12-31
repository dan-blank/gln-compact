import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.MeasureTheory.ScalingDichotomy
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.WindowedSiegelSet
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NumberField.AdelicCentre

open MeasureTheory Set IsDedekindDomain NumberField MeasureTheory.ScalingDichotomy
open scoped ENNReal

noncomputable section

namespace NumberField.AdelicVolume

section Adelic

open AutomorphicForm AutomorphicForm.AdelicSiegelSet NumberField.AdelicLevel

variable (F : Type) [Field F] [NumberField F]

variable {F}

def archDetNorm (v₀ : InfinitePlace F) (g : AdelicGL2 (𝓞 F) F) : ℝ :=
  ‖((archComponent F v₀ (glArch (𝓞 F) F g) : GL (Fin 2) v₀.Completion) :
      Matrix (Fin 2) (Fin 2) v₀.Completion).det‖

end Adelic

end NumberField.AdelicVolume

end
