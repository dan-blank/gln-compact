import Functoriality.Statements.CentreFiniteness.AnalyticDefs
import Functoriality.Statements.AutomorphicForms.CentralCharacter.CapelliTrace
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
noncomputable section
namespace AutomorphicRepComparison.Z
open AutomorphicRepresentation
abbrev MatrixTupleIndex (T : Type) (n : ℕ) := T × Fin n × Fin n
variable {T : Type} {n : ℕ}
end AutomorphicRepComparison.Z
