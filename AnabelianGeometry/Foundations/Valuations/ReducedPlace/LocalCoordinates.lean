import Mathlib
import AnabelianGeometry.Foundations.Valuations.ReducedPlace.ImageRing

noncomputable section

namespace PadicSections
namespace G
namespace ReducedPlaceLocalCoordinates

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  IntegralValuedSubring MoebiusPointInjective ReducedPlaceImageRing

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem ps_c (D : Dat l a u) (c : HE.Cl K) (hc : c ∈ u) :
    ps D ⟨cM l a c, cM_mem D c hc⟩ = algebraMap (RatFunc (ClosureResidueField u)) _ (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (res u c hc)) :=
  D.jC c hc (cM_mem D c hc)

theorem coe_c (c : ClosureResidueField u) : ((cM l (abar u a) c : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
    algebraMap (RatFunc (ClosureResidueField u)) _ (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)) c) := rfl

theorem cst (D : Dat l a u) (i : Fin n) (c : ClosureResidueField u) :
    ∃ x, ∃ hx : x ∈ ResidueDiscSubring D i, ((cM l (abar u a) c : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
      ps D ⟨x, hx.1⟩ := by
  obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective c
  refine ⟨cM l a c'.1, ⟨cM_mem D c'.1 c'.2, fun W' be _ _ => ⟨c'.1, (u.valuation_le_one_iff _).2 c'.2, ?_⟩⟩, ?_⟩
  · rw [constantHom_apply₃, sub_self, Valuation.map_zero]; exact zero_lt_one
  · rw [coe_c, ps_c D c'.1 c'.2]; rfl

end ReducedPlaceLocalCoordinates
end G
end PadicSections
