import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.Defs
import GaussianModel.SteinbergRankThree.ArithmeticGroup.InvariantMean

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open Filter Topology MeasureTheory
open scoped MatrixGroups NNReal

variable [Datum]

instance isHaarMeasure_comap : (volume.comap G.toGt).IsHaarMeasure := .comap (mH := inferInstance) volume G.isOpenEmbedding_toGt

end SteinbergRankThree.Gauss.Count.Points
