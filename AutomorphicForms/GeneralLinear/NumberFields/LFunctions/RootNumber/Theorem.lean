import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Composition
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.LocalEquationUniqueness
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.IwahoriConstants
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.PositiveConstants
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.FunctionalEquationConstants
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.ArchimedeanConstant
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.ProductFormulaRational
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Lift
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.GodementJacquetTwist
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.TwistedEquations
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Inductivity
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.DedekindZeta
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.ProductFormula
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.DeepTwists
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.ArtinExponent

namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem three : Three := three_of s_cancel eqnApi s_zeta s_eps iwahoriConstants_holds s_side explicitFunctionalEquationStep_holds s_arch rationalRootNumberProductStep_holds s_lift explicitGodementJacquetStep_holds s_twist s_ind dedekindZetaRootNumberOne_holds numberFieldRootNumberProductStep_holds

theorem joinEps : JoinEps := joinEps_of three

theorem equal (t : AllWeakTransfers) (h : Match) : ∀ R : Family, IsRec R → ∀ (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K], Local K ∧ Iwahori K ∧ Product K ∧ Equal K R :=
  equal_of one (numberFieldConductorFormulaStep_holds eqnApi s_codim (s_mass s_codim) s_zeta herbrandIntegralFormula_holds) three s_codim s_lift s_deep s_equal t h

end GeneralLinearForms.EpsilonFactors₂
