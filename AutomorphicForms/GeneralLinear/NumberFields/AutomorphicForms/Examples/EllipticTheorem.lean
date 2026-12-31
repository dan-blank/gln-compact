import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.EigenformGL2
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.PrimePowerHeckeOperators
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.ClassicalAdelicCorrespondence
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.UEigenvector
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.ConstantFunction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RamanujanTau
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.DiscriminantForm
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.DiscriminantSatoTate
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.WeierstrassEquations
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.WeightOneExponents
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.EllipticCurves
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.VarietiesFromTransfers

namespace GeneralLinearForms.Examples₂

theorem dictionary : AutomorphicFormDictionary := classicalAdelicEigenformStep_holds (s_one ℚ) fun _ χ b f => s_pow χ b f
theorem forms : Forms := s_forms (s_one ℚ) dictionary (s_sharp ℚ) (s_const ℚ (s_cos ℚ)) s_tau
theorem examples : Examples := ⟨dictionary, forms, s_ends forms.discriminant, s_curves⟩
theorem elliptic_of : MainTheorems₃.Result → MainTheorems₃.Varieties → Elliptic := s_ell fun K _ _ => s_exp K (s_const K (s_cos K))
end GeneralLinearForms.Examples₂
