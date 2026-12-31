import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.DefinitionProperties
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GT
theorem sanRot : ExpEqRotation := fun θ => by
  have := AutomorphicRepresentationsGL.CM.exp_W θ
  simpa [AutomorphicRepresentationsGL.matrixExpGL, AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix, ex] using this
end GT
