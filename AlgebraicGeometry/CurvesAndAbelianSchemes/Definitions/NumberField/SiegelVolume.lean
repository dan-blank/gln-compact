import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.CentreCutSiegelSet
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.MeasureTheory.ContractionDecay
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.SiegelCoordinates

open MeasureTheory Set IsDedekindDomain NumberField Matrix
open scoped ENNReal

noncomputable section

namespace NumberField

namespace SiegelVolume

open AutomorphicForm AutomorphicForm.AdelicSiegelSet AutomorphicForm.SiegelCoordinates
  NumberField.AdelicLevel NumberField.AdelicVolume

variable (F : Type) [Field F]

variable [NumberField F]

section Contraction

variable {F}

def xAt (w : InfinitePlace F) (g : AdelicGL2 (𝓞 F) F) : ℂ :=
  xCoord (((archComponent F w (glArch (𝓞 F) F g) : GL (Fin 2) w.Completion) :
    Matrix (Fin 2) (Fin 2) w.Completion).map (InfinitePlace.Completion.extensionEmbedding w))

end Contraction

end SiegelVolume

end NumberField
