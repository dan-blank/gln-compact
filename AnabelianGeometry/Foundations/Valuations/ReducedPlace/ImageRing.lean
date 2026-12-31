import Mathlib
import AnabelianGeometry.Foundations.Valuations.ReducedPlace.ResidueDiscRing
import AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.DistinctResidues

noncomputable section

namespace PadicSections
namespace G
namespace ReducedPlaceImageRing

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  IntegralValuedSubring MoebiusPointInjective

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

def ps (D : Dat l a u) : D.w →+* AlgebraicClosure (RatFunc (ClosureResidueField u)) := D.j.comp (IsLocalRing.residue D.w)

end ReducedPlaceImageRing
end G
end PadicSections
