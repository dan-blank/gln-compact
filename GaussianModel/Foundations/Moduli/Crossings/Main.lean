import GaussianModel.Foundations.Moduli.Crossings.LongOrbits
import GaussianModel.Foundations.Moduli.Crossings.Landau
import GaussianModel.Foundations.Motives.Crossings.LocalBounds
import GaussianModel.Foundations.RiemannHypothesisAndCodes

namespace GaussianFoundations.Moduli
variable [PrimePowers]

instance infinitelyMany : InfinitelyMany := ⟨fun c => Crossings.infinite c⟩

end GaussianFoundations.Moduli
