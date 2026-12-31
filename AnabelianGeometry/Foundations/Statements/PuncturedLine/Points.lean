import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.FrobeniusDensity
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Density
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.CrossedMaps

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open Classical

variable {K : Type} [Field K]

def geometricallyDistinctPlaces {K1 : Type} [Field K1] (p : ℕ) (u u' : ValuationSubring (HE.Cl K1)) : Prop :=
  ∃ y : HE.Cl K1, (∀ g : HE.GK K1, GenusZeroPrimeToP.FixesConstants₂ p g → g y = y) ∧ ¬ (y ∈ u ↔ y ∈ u')

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
