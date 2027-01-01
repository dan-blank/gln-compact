import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.Hypothesis
import AutomorphicForms.GeneralLinear.Assembly.Artin.Exponents
import AutomorphicForms.GeneralLinear.Assembly.Artin.Shifts
import AutomorphicForms.GeneralLinear.Assembly.Artin.UnitarySatakeParameter
import AutomorphicForms.GeneralLinear.Assembly.Artin.EulerFactorTraces
import AutomorphicForms.GeneralLinear.Assembly.Artin.DeterminantTwist
import AutomorphicForms.GeneralLinear.Assembly.Artin.Weight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.UnderRamanujan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

structure Frame0 : Type 1 where
  Z : Type
  [grp : Group Z]
  [top : TopologicalSpace Z]
attribute [instance] Frame0.grp Frame0.top
theorem auxiliary_parameter_step_holds : Mns := dirichletMeanRulesImplication_holds s_chr
theorem degs : Degs := s_deg auxiliary_parameter_step_holds
theorem was : Was := cuspidalSumRulesImplication_holds auxiliary_parameter_step_holds s_chr
variable [RamH]

end GeneralLinearForms.UnderRamanujan
