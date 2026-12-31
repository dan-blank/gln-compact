import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts
import AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants
import AnabelianGeometry.Foundations.Valuations.TameInertia.ProRPartOfInertia
import AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main

noncomputable section

namespace PadicSections
namespace G

def FinitelyManyZeros : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : HE.kz (F := ZMod p) p), t ≠ 0 →
    {w : ValuationSubring (HE.kz (F := ZMod p) p) | w.valuation t < 1}.Finite

end G
end PadicSections
