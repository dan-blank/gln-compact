import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction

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

def galoisProjection : TowerExtensionGroup (A := A) l S hm →* HE.GK K := (MonoidHom.fst _ _).comp (sub l S hm).subtype

def jx : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) →* (galoisProjection (A := A) l S hm).ker where
  toFun σ := ⟨⟨(1, σ.toRingEquiv), fun y => by
      show σ (algebraMap L _ y) = algebraMap L _ (mA 1 y)
      rw [action_one_apply_of_mul₃ hm, σ.commutes]⟩, MonoidHom.mem_ker.mpr rfl⟩
  map_one' := Subtype.ext (Subtype.ext (Prod.ext rfl (RingEquiv.ext fun _ => rfl)))
  map_mul' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext (mul_one 1).symm (RingEquiv.ext fun _ => rfl)))

end Ex


section Lv

variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
  (p g l : ℕ) {n : ℕ} (S : Fin n → HPlace (HE.Cl K) L) {mA : HE.GK K → L ≃+* L}
  (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x))

structure Leaves : Prop where
  tg : IsTopologicalGroup (TowerExtensionGroup (A := A) l S hm)
  cpt : CompactSpace (TowerExtensionGroup (A := A) l S hm)
  t2 : T2Space (TowerExtensionGroup (A := A) l S hm)
  td : TotallyDisconnectedSpace (TowerExtensionGroup (A := A) l S hm)
  lift : ∀ g₁ : HE.GK K, ∃ gh : RingAut (CurveTowerField (A := A) l S),
    ∀ y : L, gh (algebraMap L _ y) = algebraMap L _ (mA g₁ y)
  j_bijective : Function.Bijective (jx (A := A) l S hm)
  jcont : Continuous (jx (A := A) l S hm)
  jopen : IsOpenMap (jx (A := A) l S hm)
  inert : ∀ i : Fin n, ∃ W : towerPlace (HE.Cl K) L A l (Set.range S),
    twOverSet (HE.Cl K) L {S i} _ W.1 ∧
    ∃ σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S), twStab W = (Subgroup.zpowers σ).topologicalClosure
  den : ∀ (N : Subgroup (HE.GK K)), IsOpen (N : Set (HE.GK K)) → N.Normal → ∀ (g₀ : HE.GK K)
    (S' : Set (ValuationSubring K)), S'.Finite →
    ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u ∉ S' ∧ ∃ (ph : HE.GK K) (d : ℕ),
      HE.DegIs p u d ∧ HE.Fr p ph u d ∧ g₀⁻¹ * ph ∈ N
  red : ∃ S₀ : Set (ValuationSubring K), S₀.Finite ∧ HR.InertiaInnerOutside (galoisProjection (A := A) l S hm) S₀ ∧
    ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ →
    ∃ d : ℕ, HE.DegIs p u d ∧
    ∃ (L' A' : Type) (_ : Field L') (_ : Field A') (_ : Algebra (HR.kF (K := K) p) L') (_ : Algebra L' A')
      (S' : Fin n → HPlace (HR.kF (K := K) p) L'), HR.IsHyperbolicCurveData (HR.kF (K := K) p) L' A' g S' ∧
    ∃ sp : towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S') ≃ₜ* (galoisProjection (A := A) l S hm).ker,
      (∀ (i : Fin n) (W' : towerPlace (HE.Cl K) L A l (Set.range S)), twOverSet (HE.Cl K) L {S i} _ W'.1 →
        ∃ W : towerPlace (HR.kF (K := K) p) L' A' l (Set.range S'),
          twOverSet (HR.kF (K := K) p) L' {S' i} _ W.1 ∧
          ∃ f : (galoisProjection (A := A) l S hm).ker, (twStab W).map sp.toMulEquiv.toMonoidHom =
            MulAut.conj f • (twStab W').map (jx (A := A) l S hm)) ∧
    ∃ ph : twT (HR.kF (K := K) p) L' A' l (Set.range S') ≃+* twT (HR.kF (K := K) p) L' A' l (Set.range S'),
      twFrob (p ^ d) ph ∧ HR.KeepsS l S' ph ∧
      ∃ e : TowerExtensionGroup (A := A) l S hm, HE.Fr p (galoisProjection l S hm e) u d ∧ HR.MarkingIntertwinesConj (galoisProjection (A := A) l S hm).ker l S' ph sp e

end Lv

theorem below_act {K : Type} [Field K] (g₁ : HE.GK K) (u : ValuationSubring (HE.Cl K)) :
    HE.below (HE.act g₁ u) = HE.below u := by
  ext x
  show g₁.symm (algebraMap K (HE.Cl K) x) ∈ u ↔ algebraMap K (HE.Cl K) x ∈ u
  rw [AlgEquiv.commutes]

end CurveWithGaloisAction
end G
end PadicSections
