import GaussianModel.Varieties.PointCounts.Main
import GaussianModel.Varieties.PointCounts.IntegralModel
import GaussianModel.Varieties.Pascal.Existence
import GaussianModel.Varieties.Tate.Main

namespace GaussianVarieties
open Statement Ground

theorem holds [Ground] : Holds := ⟨germs, gal, Weil.acts.theorem1, germs_const, isLocallyConstant_gal, Count.theorem2, Count.theorem3⟩

end GaussianVarieties
