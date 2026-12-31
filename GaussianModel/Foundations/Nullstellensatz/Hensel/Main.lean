import GaussianModel.Foundations.Nullstellensatz.Hensel.Newton
import GaussianModel.Foundations.Nullstellensatz.Hensel.GaloisGroupOfLimit
import GaussianModel.Foundations.Nullstellensatz.Symmetry.CompactLieGroups
import GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Main

namespace GaussianFoundations.Nullstellensatz

theorem theoremB : TheoremB := Hensel.theoremB_of prop86

theorem theorem89Closed : UltraproductSeparablyClosed := Hensel.theorem89Closed_of theoremB

end GaussianFoundations.Nullstellensatz
