import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.MeasureData
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.ConstantTerm
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.LocalHecke.SmoothVectors
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NumberField.AdelicLevel

open IsDedekindDomain NumberField MeasureTheory Matrix
open FLT.SmoothVectors
open AutomorphicForm

noncomputable section

namespace AutomorphicForm

variable (F : Type) [Field F] [NumberField F]

def finiteAdelicGL2Subgroup : Subgroup (AdelicGL2 (𝓞 F) F) :=
  MonoidHom.ker (NumberField.AdelicLevel.glArch (𝓞 F) F)

end AutomorphicForm

end
