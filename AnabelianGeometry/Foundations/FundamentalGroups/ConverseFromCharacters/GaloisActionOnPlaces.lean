import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.FrobeniusPowers
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.SUnits
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G
namespace GaloisActionOnPlaces₂

open CapD GenusZeroPrimeToP

variable {K : Type} [Field K]

theorem mem_act {s : HE.GK K} {u : ValuationSubring (HE.Cl K)} {a : HE.Cl K} :
    a ∈ HE.act s u ↔ s.symm a ∈ u := Iff.rfl

theorem below_act (s : HE.GK K) (u : ValuationSubring (HE.Cl K)) : HE.below (HE.act s u) = HE.below u := by
  ext a
  change s.symm (algebraMap K (HE.Cl K) a) ∈ u ↔ algebraMap K (HE.Cl K) a ∈ u
  rw [AlgEquiv.commutes]

end GaloisActionOnPlaces₂
end G
end PadicSections
