import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.FamiliesAndTraces
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.Padding
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.QuadraticExtension
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
namespace SymmetricPowerDeduction
variable {W : AutomorphicData} (H : Hyp W)
include H
theorem main_aux : FamiliesAndTraces.Aux W := ⟨ifNice H, GlobalParameters₂.ifReal H, GlobalParameters₂.cuspidalBaseChangeExists_of_hyp H, l55 H, isobaricParameterComparison_holds H⟩
theorem main_C1 : C1 W := FamiliesAndTraces.c1 H (main_aux H)
theorem main_tensorTransferPrimeRanks : TensorTransferPrimeRanks W := GlobalParameters₂.tensorTransferPrimeRanks_of_hypotheses H (ifOrd H) (main_C1 H)
theorem main_unitaryTensorTransferOddPrimeRank : UnitaryTensorTransferOddPrimeRank W := FamiliesAndTraces.unitaryTensorTransferOddPrimeRank_of_primeRanks H (main_aux H) (main_tensorTransferPrimeRanks H)
theorem main_weakTensorProductTransfer : WeakTensorProductTransfer W := FamiliesAndTraces.weakTensorProductTransfer_of_oddPrimeRank H (main_aux H) (main_unitaryTensorTransferOddPrimeRank H)
theorem main_temperedAECriterion : TemperedAECriterion W := FamiliesAndTraces.temperedAECriterion_of_weakTensorProductTransfer H (main_aux H) (main_weakTensorProductTransfer H)
theorem main_archimedeanTemperedOfTemperedAE : ArchimedeanTemperedOfTemperedAE W := FamiliesAndTraces.archimedeanTemperedOfTemperedAE_of_tensorTransfer H (main_aux H) (main_unitaryTensorTransferOddPrimeRank H) (main_weakTensorProductTransfer H)
theorem main_C2 : C2 W := FamiliesAndTraces.c2 H (main_weakTensorProductTransfer H) (main_archimedeanTemperedOfTemperedAE H)
theorem main_C3 : RamanujanRankLeFive₂ W := FamiliesAndTraces.c3 (main_temperedAECriterion H) (main_archimedeanTemperedOfTemperedAE H)
theorem main_C4 : SymmetricPowerIsobaricLift W := FamiliesAndTraces.c4 H (ifOrd H) (main_C2 H) (main_C3 H)
theorem main_ramanujanSelbergRankTwo : RamanujanSelbergRankTwo W := FamiliesAndTraces.ramSel H (main_C3 H)
omit H in
theorem main_FieldFacts : FieldFacts := GlobalParameters₂.fieldFacts
end SymmetricPowerDeduction
