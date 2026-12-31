import GaussianModel.Foundations.Laurent.Dirichlet.HarmonicMeasure
import GaussianModel.Foundations.CompactLieGroups.RankOne.Rotation

noncomputable section
namespace GaussianFoundations.Laurent.Poisson
open MeasureTheory GaussianFoundations.Lie Dirichlet

scoped instance : MeasurableSpace S3 := borel _
scoped instance : CGroup S3 := { borel := ⟨rfl⟩ }

end GaussianFoundations.Laurent.Poisson
