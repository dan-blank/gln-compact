import AutomorphicForms.GeneralLinear.Assembly.Towers.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans
open Pair Uniq

theorem match_tr_sum {k ι : Type} [Field k] [NumberField k] (s : Finset ι) (γ : ι → Sys k) : tr (∑ i ∈ s, γ i) = ∑ i ∈ s, tr (γ i) := by
  funext v
  simp only [tr, Finset.sum_apply]
  exact map_sum Multiset.sumAddMonoidHom _ s

end GeneralLinearForms.LanglandsGroupStatements
