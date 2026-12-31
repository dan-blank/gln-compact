import AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.UnconditionalSteps

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements
open SteinbergForms.Statement (IsIrreducibleCover)

section
variable {k : Type} [Field k] [NumberField k] (K : Type) [Field K] [NumberField K] [Algebra k K]
variable {K} in
def Lift (α : Sys k) (β : Sys K) : Prop := ∀ᶠ w : Pl K in cofinite, w.asIdeal.inertiaDeg (𝓞 k) = 1 → β w = α (w.under (𝓞 k))
end
end GeneralLinearForms.NoTransfers
