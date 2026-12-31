import AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.UniquenessStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.SatoTate.Statement

open NumberField Filter Topology RamanujanSelberg Matrix

set_option linter.dupNamespace false
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Unique3
open Shape LanglandsGroupUniqueness
variable {L : Langlands} (s : Splitting L) {K : Type} [Field K] [NumberField K] (ε : K →+* Qbar)

abbrev Fix : Subgroup (Qbar ≃ₐ[ℚ] Qbar) := ⨅ a, MulAction.stabilizer (Qbar ≃ₐ[ℚ] Qbar) (ε a)
end GeneralLinearForms.MainStatements₂.Unique3
