import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.TrivialValuationRing

noncomputable section
namespace PadicSections
namespace G

theorem comap_ne_top_of_isIntegral {L E : Type} [Field L] [Field E] [Algebra L E] [Algebra.IsIntegral L E]
    (W : ValuationSubring E) (hW : W ≠ ⊤) : W.comap (algebraMap L E) ≠ ⊤ :=
  fun h => hW (top_of_comap W h)

end G
end PadicSections
