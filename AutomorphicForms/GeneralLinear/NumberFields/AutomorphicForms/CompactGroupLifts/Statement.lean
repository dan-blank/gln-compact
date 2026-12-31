import GaussianModel.FormsAsCovers.Statement
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses
import AutomorphicForms.GeneralLinear.Assembly.Statements.UnitaryProductLifts

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def ExactLifts (k : Type) [Field k] [NumberField k] : Prop := ∀ (s : ℕ) (f : Fin s → Form k), (∀ i, Eigen (f i)) →
  (∀ v, (∀ i, ∃ a, Sat v (f i).φ a) → ∃ U, SatAt f v U) ∧
  ∀ (m : ℕ) (r : Param (UnitaryGroupProduct fun i => (f i).n) m), ∃ Y : RealIsobaricSum k, Y.rank = m ∧ Y.Unitary ∧ ∀ v, LiftAt f r Y v

end GeneralLinearForms.Link
