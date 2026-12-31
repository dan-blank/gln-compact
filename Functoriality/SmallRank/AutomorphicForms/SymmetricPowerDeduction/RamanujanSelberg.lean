import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.FamiliesAndTraces
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.Padding
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.QuadraticExtension
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
namespace SymmetricPowerDeduction
variable {W : AutomorphicData} (H : Hyp W)
include H
omit H in
theorem main_FieldFacts : FieldFacts := GlobalParameters₂.fieldFacts
end SymmetricPowerDeduction
