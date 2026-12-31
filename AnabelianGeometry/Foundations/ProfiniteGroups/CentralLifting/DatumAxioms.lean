import AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.Filtration
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

def LfSdAx (D : SdDatum l) : Prop := freeRankFormulaByCharacters D ∧ sdRes D ∧ sdNm D ∧ characterLiftRankFormula D

end G
end PadicSections

end
