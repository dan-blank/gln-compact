import AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableFunctions
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open ProjectiveLineFamily GenusZeroMaximalIdealLemmas

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

def ExistsQbarValuationSubringOverPrime : Prop := ∀ p : ℕ, p.Prime → ∃ PP : ValuationSubring Qb, PP.valuation (p : Qb) < 1

end HR
end G
end PadicSections
