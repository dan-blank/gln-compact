import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.AllFieldsStatement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.InfinitePlaces.ArtinStatement
import AutomorphicForms.GeneralLinear.BridgeTransfers.Statement

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def ConsequencesOfTransfers : Prop := AdelicTransferComparison.Transfers → Main.Laplace ∧ ∀ (K : Type) [Field K] [NumberField K], Main.Everywhere K ∧ Main.SelbergClass ℚ K ∧ Standard K ∧
  (Lifts K → Grand K) ∧ ∀ (M : Type) [Field M] [NumberField M] [Algebra K M], C1 K M ∧ BaseChangeExists K M

end GeneralLinearForms.Link
