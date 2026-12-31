import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.TransfersStatement
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.Statement
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Statement

namespace GeneralLinearForms.Link.ST
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def Exponents (K : Type) [Field K] [NumberField K] : Prop := ∀ (π : ModelCorollaries.Statement.CuspFormAnyRank K) l, GeneralLinearForms.ExactTransfers.HasIsobaricInfinitesimalCharacter₂ π.params l →
  (Spread π.params ↔ ∃ τ, ∃ z ∈ l τ, ∃ w ∈ l τ, z ≠ w)

end GeneralLinearForms.Link.ST
