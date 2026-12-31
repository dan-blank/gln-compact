import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.SeparatingElement
import AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.TranscendentalNotPower
import AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.NonseparatingIsPower

noncomputable section
namespace PadicSections
namespace G
namespace FiniteOrbitFixedElement

open Polynomial IntermediateField

variable {K : Type} [Field K] {L : Type} [Field L] [Algebra (HE.Cl K) L]

def stab (mA : HE.GK K → L ≃+* L) (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) (x : L) :
    Subgroup (HE.GK K) where
  carrier := {g | mA g x = x}
  one_mem' := by
    show mA 1 x = x
    exact CurveWithGaloisAction.action_one_apply_of_mul₃ hm x
  mul_mem' := fun {a b} ha hb => by
    show mA (a * b) x = x
    rw [hm, show mA b x = x from hb, show mA a x = x from ha]
  inv_mem' := fun {a} ha => by
    show mA a⁻¹ x = x
    apply (mA a).injective
    rw [← hm, mul_inv_cancel, CurveWithGaloisAction.action_one_apply_of_mul₃ hm, show mA a x = x from ha]

end FiniteOrbitFixedElement
end G
end PadicSections
