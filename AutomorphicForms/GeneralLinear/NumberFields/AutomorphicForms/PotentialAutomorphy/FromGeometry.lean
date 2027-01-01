import GaussianModel.Ramanujan.AutomorphicInduction.Characters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RankTwo

namespace GeneralLinearForms.Descent

theorem toCore (t : AdelicTransferComparison.Transfers) : RationalInductionAndBaseChange → Geo → Potential → Core :=
  RankTwoByInduction.core t fun _ _ _ _ two => RankTwoByInduction.movedChars two
theorem endP : AdelicTransferComparison.Transfers → ParametersOfPotentialAutomorphy := endP_of toCore
theorem conclusionsOfTransfersAndPotential_of_geometry (hG : Link.A.Geo) : ConclusionsOfTransfersAndPotential := endT_of_core toCore hG
end GeneralLinearForms.Descent
