import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FaithfulAction
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TorsionFree

namespace PadicSections
namespace G

variable {l : ℕ}

def QuotientTotallyDisconnected (l : ℕ) : Prop := ∀ D : SdDatum l, TotallyDisconnectedSpace (DatumQuotientGroup D)

def QuotientIsProL (l : ℕ) : Prop := ∀ D : SdDatum l, CgProL l (DatumQuotientGroup D)

end G
end PadicSections
