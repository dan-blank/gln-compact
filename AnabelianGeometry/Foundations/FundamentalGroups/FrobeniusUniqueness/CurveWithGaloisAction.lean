import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.Main
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Descent
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Lattice
import AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.Main
import AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.MatrixRepresentation
import AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerArbitraryGenus

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace CurveWithGaloisAction

open B

section Ex

variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
  (l : ℕ) {n : ℕ} (S : Fin n → HPlace (HE.Cl K) L) (mA : HE.GK K → L ≃+* L)

abbrev CurveTowerField : Type := ↥(twT (HE.Cl K) L A l (Set.range S))

variable {mA}

omit [Algebra (HE.Cl K) L] in
theorem action_one_apply_of_mul₃ (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) (y : L) : mA 1 y = y := by
  have h := hm 1 1 y
  rw [mul_one] at h
  exact (mA 1).injective h.symm

def sub (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) :
    Subgroup (HE.GK K × RingAut (CurveTowerField (A := A) l S)) where
  carrier := {x | ∀ y : L, x.2 (algebraMap L _ y) = algebraMap L _ (mA x.1 y)}
  one_mem' := fun y => by
    show algebraMap L _ y = algebraMap L _ (mA 1 y)
    rw [action_one_apply_of_mul₃ hm]
  mul_mem' := fun {x z} hx hz y => by
    show x.2 (z.2 _) = _
    rw [hz y, hx, ← hm]
    rfl
  inv_mem' := fun {x} hx y => by
    show x.2.symm (algebraMap L _ y) = algebraMap L _ (mA x.1⁻¹ y)
    rw [RingEquiv.symm_apply_eq, hx, ← hm, mul_inv_cancel, action_one_apply_of_mul₃ hm]

variable (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x))

abbrev TowerExtensionGroup : Type := ↥(sub (A := A) l S hm)

def emb (e : TowerExtensionGroup (A := A) l S hm) : HE.GK K × (CurveTowerField (A := A) l S → CurveTowerField (A := A) l S) := (e.1.1, fun z => e.1.2 z)

@[reducible] def towerPointwiseTopology₂ : TopologicalSpace (CurveTowerField (A := A) l S → CurveTowerField (A := A) l S) :=
  @Pi.topologicalSpace (CurveTowerField (A := A) l S) (fun _ => CurveTowerField (A := A) l S) (fun _ => ⊥)

instance topE : TopologicalSpace (TowerExtensionGroup (A := A) l S hm) :=
  TopologicalSpace.induced (emb l S hm) (@instTopologicalSpaceProd _ _ _ (towerPointwiseTopology₂ (A := A) l S))

end Ex


end CurveWithGaloisAction
end G
end PadicSections
