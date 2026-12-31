import Reciprocity.LocalLanglands.GodementJacquet.Main
import Reciprocity.LocalLanglands.Compatibility.ExistenceOfDatum
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Main

namespace LocalLanglandsTheory

theorem given : J_given :=
  ⟨fun F _ _ _ _ _ μ ψ δ n h pos => ⟨(WeightedShifting.testFunctions_holds F μ ψ δ n h pos).inversion, (WeightedShifting.means_all F μ ψ δ n h pos).int⟩, WeightedShifting.result⟩

theorem godementJacquet : GodementJacquet ∧ GodementJacquetRec := ⟨(godementJacquetAndParameter_of given).1, (godementJacquetAndParameter_of given).2 localGlobal.1⟩

end LocalLanglandsTheory
