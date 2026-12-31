import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.InducedFrobeniusLemmas

open NumberField Filter Complex RamanujanSelberg Matrix
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.B
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

theorem list_range (a : Multiset ℂ) : (Multiset.range a.card).map (a.toList.getD · 1) = a := by
  rw [← a.length_toList, Multiset.range, Multiset.map_coe]
  refine (congrArg _ (List.ext_getElem (by simp) fun i _ h => by simp [List.getElem?_eq_getElem h])).trans a.coe_toList

end GeneralLinearForms.B
