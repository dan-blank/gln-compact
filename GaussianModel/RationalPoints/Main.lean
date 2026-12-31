import GaussianModel.RationalPoints.Construction.Main
import GaussianModel.RationalPoints.Isotropic.Main
import GaussianModel.RationalPoints.HardConstants.Main

namespace GaussianFoundations.Points

theorem zerosArePoints : ZerosArePoints := Isotropic.zerosArePoints_of Construction.zerosAreIsotropic

theorem main : PointsAreZeros ∧ ZerosArePoints ∧ HardExampleExists := ⟨pointsAreZeros, zerosArePoints, hardExampleExists⟩

end GaussianFoundations.Points

