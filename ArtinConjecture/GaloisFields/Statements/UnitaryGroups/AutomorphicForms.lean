import Functoriality.SmallRank.Statements.CuspForms.Statement
import Functoriality.SmallRank.Statements.SymplecticTransfer.Defs
import ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AdelicPoints
import Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Complex
namespace ArtinGalois.UGrpF

section blocks
variable {A : Type} [CommRing A] {N : ℕ}

def BlockDiagonalLevi (β : Fin N → ℕ) (A : Type) [CommRing A] : Subgroup (GL (Fin N) A) where
  carrier := {g | (∀ a b, β a ≠ β b → g.val a b = 0) ∧ (∀ a b, β a ≠ β b → (g⁻¹).val a b = 0)}
  one_mem' := ⟨fun a b h => by simp [one_apply, show a ≠ b from fun e => h (e ▸ rfl)],
    fun a b h => by simp [one_apply, show a ≠ b from fun e => h (e ▸ rfl)]⟩
  mul_mem' {x y} hx hy := by
    refine ⟨fun a b h => ?_, fun a b h => ?_⟩
    · simp only [Units.val_mul, mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : β a = β c
      · rw [hy.1 c b (hc ▸ h), mul_zero]
      · rw [hx.1 a c hc, zero_mul]
    · simp only [_root_.mul_inv_rev, Units.val_mul, mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : β a = β c
      · rw [hx.2 c b (hc ▸ h), mul_zero]
      · rw [hy.2 a c hc, zero_mul]
  inv_mem' {x} hx := ⟨hx.2, by simpa using hx.1⟩

end blocks

variable (Kp : Type) [Field Kp] [NumberField Kp]

structure AdelicGroupData where
  H : Type
  [grp : Group H]
  [top : TopologicalSpace H]
  [mea : MeasurableSpace H]
  N : ℕ
  β : Fin N → ℕ
  Γ : Subgroup H
  𝒩 : Set (Subgroup H)
  split : Set (RamanujanSelberg.Pl Kp)
  jS : (v : RamanujanSelberg.Pl Kp) → BlockDiagonalLevi β (v.adicCompletion Kp) → H
  LocalSubgroup₂ : RamanujanSelberg.Pl Kp → Subgroup H

attribute [instance] AdelicGroupData.grp AdelicGroupData.top AdelicGroupData.mea

variable {Kp}
namespace AdelicGroupData
variable (D : AdelicGroupData Kp)

def IsCusp (σ : Submodule ℂ (D.H → ℂ)) : Prop :=
  ∃ (μ : Measure D.H) (F : Set D.H), μ.IsHaarMeasure ∧ IsFundamentalDomain D.Γ F μ ∧ SymplecticTransfer.CuspRep D.Γ D.𝒩 μ F σ

def Cusp : Type := {σ : Submodule ℂ (D.H → ℂ) // D.IsCusp σ}

end AdelicGroupData

end ArtinGalois.UGrpF

namespace ArtinGalois.UGrpF
open ArtinGalois.UGrp IsDedekindDomain
section concrete
variable {Kp : Type} [Field Kp] [NumberField Kp] {n : ℕ} (D : Datum Kp (Fin n))

def mA (g : UnitaryAdelicPoints₂ D) : Matrix (Fin n) (Fin n) (Q (A Kp) (algebraMap Kp (A Kp) D.d)) := (g : GL (Fin n) _).val

def coA (g : UnitaryAdelicPoints₂ D) : (Fin n → Fin n → A Kp × A Kp) × (Fin n → Fin n → A Kp × A Kp) :=
  (fun i j => ((mA D g i j).re, (mA D g i j).im), fun i j => ((mA D g⁻¹ i j).re, (mA D g⁻¹ i j).im))

def topA : TopologicalSpace (UnitaryAdelicPoints₂ D) := TopologicalSpace.induced (coA D) inferInstance

def herm (x y : Fin n → Q Kp D.d) : Q Kp D.d := ∑ i, ∑ j, star (x i) * D.H i j * y j

def perp (X : Set (Fin n → Q Kp D.d)) : Set (Fin n → Q Kp D.d) := {y | ∀ x ∈ X, herm D x y = 0}

def vA (x : Fin n → Q Kp D.d) : Fin n → Q (A Kp) (algebraMap Kp (A Kp) D.d) :=
  fun i => quadraticRingMap (algebraMap Kp (A Kp)) D.d (x i)

def adelicSpan₂ (X : Set (Fin n → Q Kp D.d)) : Submodule (Q (A Kp) (algebraMap Kp (A Kp) D.d))
    (Fin n → Q (A Kp) (algebraMap Kp (A Kp) D.d)) := Submodule.span _ (vA D '' X)

def IsoSub (X : Submodule (Q Kp D.d) (Fin n → Q Kp D.d)) : Prop := X ≠ ⊥ ∧ ∀ x ∈ X, ∀ y ∈ X, herm D x y = 0

def stabilizerUnipotentRadical (X : Submodule (Q Kp D.d) (Fin n → Q Kp D.d)) : Subgroup (UnitaryAdelicPoints₂ D) := Subgroup.closure
  {g | (∀ x ∈ X, mA D g *ᵥ vA D x = vA D x) ∧ (∀ y ∈ perp D X, mA D g *ᵥ vA D y - vA D y ∈ adelicSpan₂ D X) ∧
    ∀ z, mA D g *ᵥ z - z ∈ adelicSpan₂ D (perp D X)}

def Split (v : RamanujanSelberg.Pl Kp) : Prop := ∃ s : Kv v, s * s = pv v (algebraMap Kp (A Kp) D.d)

def sOf (v : RamanujanSelberg.Pl Kp) : Kv v := Classical.epsilon fun s : Kv v => s * s = pv v (algebraMap Kp (A Kp) D.d)

def prS (v : RamanujanSelberg.Pl Kp) (g : UnitaryLocalPoints D v) : Matrix (Fin n) (Fin n) (Kv v) :=
  fun i j => (ent D v g i j).re + (ent D v g i j).im * sOf D v

def jSv (v : RamanujanSelberg.Pl Kp) (B : GL (Fin n) (Kv v)) : UnitaryAdelicPoints₂ D := Classical.epsilon fun g : UnitaryAdelicPoints₂ D =>
  (∀ w, w ≠ v → loc D w g = 1) ∧ locInf D g = 1 ∧ prS D v (loc D v g) = B.val

def KOv (v : RamanujanSelberg.Pl Kp) : Subgroup (UnitaryAdelicPoints₂ D) := Subgroup.closure
  {g | (∀ w, w ≠ v → loc D w g = 1) ∧ locInf D g = 1 ∧ IsIntegralUnitaryPoint D v (loc D v g)}

def ud : AdelicGroupData Kp where
  H := UnitaryAdelicPoints₂ D
  top := topA D
  mea := @borel _ (topA D)
  N := n
  β := fun _ => 0
  Γ := (rat D).range
  𝒩 := {U | ∃ X, IsoSub D X ∧ U = stabilizerUnipotentRadical D X}
  split := {v | Split D v}
  jS v B := jSv D v ⟨B.1, (B⁻¹).1.1, by simp, by simp⟩
  LocalSubgroup₂ := KOv D

variable {K : Type} [Field K] [NumberField K] [Algebra Kp K] (E : Ext D K)

end concrete
end ArtinGalois.UGrpF
