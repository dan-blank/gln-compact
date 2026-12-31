import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Products
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.GlobalClauses
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.LocalClauses
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.MaassFormsAtLevel

namespace GeneralLinearForms.Fields

theorem endGlobal (C : Descent.Core) : EndGlobal := endGlobal_of s_start s_add s_more C
theorem endGood (lo : GoodFieldModel.EndLocal) (C : Descent.Core) : EndGood := endGood_of s_added s_level lo C (endGlobal C)
end GeneralLinearForms.Fields
