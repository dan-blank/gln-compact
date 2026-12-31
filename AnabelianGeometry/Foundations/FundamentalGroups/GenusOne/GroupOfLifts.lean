import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.QuotientDatum
import AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.WordWeights
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.CurveWithGaloisAction

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace LA

open HR B

section ExH

variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
  (l : ℕ) {n : ℕ} (S : Fin n → HPlace (HE.Cl K) L) (H : Subgroup (HE.GK K))

variable {H} {mA : H → L ≃+* L}

omit [Algebra (HE.Cl K) L] in
theorem action_one_apply_of_mul (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) (y : L) : mA 1 y = y := by
  have h := hm 1 1 y
  rw [mul_one] at h
  exact (mA 1).injective h.symm

variable (H)

def liftPairsSubgroup (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) :
    Subgroup (H × RingAut (CurveWithGaloisAction.CurveTowerField (A := A) l S)) where
  carrier := {x | ∀ y : L, x.2 (algebraMap L _ y) = algebraMap L _ (mA x.1 y)}
  one_mem' := fun y => by
    show algebraMap L _ y = algebraMap L _ (mA 1 y)
    rw [action_one_apply_of_mul hm]
  mul_mem' := fun {x z} hx hz y => by
    show x.2 (z.2 _) = _
    rw [hz y, hx, ← hm]
    rfl
  inv_mem' := fun {x} hx y => by
    show x.2.symm (algebraMap L _ y) = algebraMap L _ (mA x.1⁻¹ y)
    rw [RingEquiv.symm_apply_eq, hx, ← hm, mul_inv_cancel, action_one_apply_of_mul hm]

variable (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x))

abbrev ExH : Type := ↥(liftPairsSubgroup (A := A) l S H hm)

def liftGroupEmbedding (e : ExH (A := A) l S H hm) : H × (CurveWithGaloisAction.CurveTowerField (A := A) l S → CurveWithGaloisAction.CurveTowerField (A := A) l S) :=
  (e.1.1, fun z => e.1.2 z)

instance topologicalSpace_liftGroup : TopologicalSpace (ExH (A := A) l S H hm) :=
  TopologicalSpace.induced (liftGroupEmbedding l S H hm) (@instTopologicalSpaceProd _ _ _ (CurveWithGaloisAction.towerPointwiseTopology₂ (A := A) l S))

end ExH

end LA
end G
end PadicSections
