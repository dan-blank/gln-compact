import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Datum
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Orbits
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Separation
import AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.Main
import AnabelianGeometry.Foundations.ProfiniteGroups.Transfer.Main
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Index
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumTopology
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumProL
import AnabelianGeometry.Foundations.ProfiniteGroups.CharacterCount.Main
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Part01
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.UnitOrder
import AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Main

namespace PadicSections
namespace G

variable {l : ℕ}

theorem cgBlockA_G2 (D : SdDatum l) (hl : l.Prime) (hrk : characterLiftRankFormula D) : InfiniteOpenConjugates (DatumQuotientGroup D) :=
  cgSd_G2 D hl hrk (quotientTotallyDisconnected_holds l) cgSdProL_holds (characterCount_prime_pow_of_lifting l) cgOrb_holds cgSep_holds
    (cgStab_holds l) (transferRankLe_holds l) cgIdx_holds

end G
end PadicSections
