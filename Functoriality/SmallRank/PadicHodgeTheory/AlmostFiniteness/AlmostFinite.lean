import Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.SectionExtension
import Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.TorsionModules
import Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Statement

open CategoryTheory PadicHodge UnitarySimilitudeShimura
universe u
namespace PerfectRingCohomology.AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime]
theorem almostFin : T.AlmostFin.{u} p := almostFin_of AlmostKernels.kernelAlmostFinite_holds AlmostKernels.kernelAlmostFinite_holds
end PerfectRingCohomology.AlmostQuasiCoherent
