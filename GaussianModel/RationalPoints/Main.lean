import GaussianModel.RationalPoints.Duality.Main
import GaussianModel.RationalPoints.Curves.Example
import GaussianModel.RationalPoints.Construction.Main
import GaussianModel.RationalPoints.Isotropic.Main
import GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.Main

namespace GaussianFoundations.Points

theorem zerosArePoints : ZerosArePoints := Isotropic.zerosArePoints_of Construction.zerosAreIsotropic

theorem main : PointsAreZeros ∧ ZerosArePoints ∧ HardExampleExists := ⟨pointsAreZeros, zerosArePoints, hardExampleExists⟩

end GaussianFoundations.Points

