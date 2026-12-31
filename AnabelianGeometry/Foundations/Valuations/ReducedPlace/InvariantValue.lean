import Mathlib
import AnabelianGeometry.Foundations.Valuations.ReducedPlace.LocalCoordinates
import AnabelianGeometry.Foundations.Curves.KummerChains.Invariant
import AnabelianGeometry.Foundations.Curves.KummerChains.ValueAtPlace
import AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.ResidueImage

noncomputable section

namespace PadicSections
namespace G
namespace ReducedPlaceStableValue

open B GenusZeroSpecialisation HR SpecialisationDatum MoebiusChainField TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  IntegralValuedSubring MoebiusPointInjective ReducedPlaceImageRing ReducedPlaceLocalCoordinates

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem hsc (d : ClosureResidueField u) : algebraMap (ClosureResidueField u) (AlgebraicClosure (RatFunc (ClosureResidueField u))) d =
    algebraMap (RatFunc (ClosureResidueField u)) _ (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)) d) :=
  IsScalarTower.algebraMap_apply (ClosureResidueField u) (RatFunc (ClosureResidueField u)) _ d

end ReducedPlaceStableValue
end G
end PadicSections
