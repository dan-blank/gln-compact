import AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.UnconditionalSteps

open NumberField Filter Complex RamanujanSelberg MeasureTheory

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
variable {k : Type} [Field k] [NumberField k] (S : Finset (Pl k))

def IsCuspidalSystemOfRank (M : ℕ) (α : Sys k) : Prop := ∃ f : Form k, f.n = M ∧ Par f S α
end GeneralLinearForms.NoTransfers
