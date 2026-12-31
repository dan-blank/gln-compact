import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate
import AnabelianGeometry.Foundations.Curves.KummerChains.Invariant

noncomputable section

namespace PadicSections
namespace G
namespace Fin0St

open B HR GenusZeroSpecialisation MoebiusChainField Fin0

variable {K : Type} [Field K]

def IsKummerCoverCusp (l k : ℕ) (p : Option (HE.Cl K)) : Prop :=
  p = none ∨ p = some 0 ∨ ∃ c : HE.Cl K, p = some c ∧ c ^ (l ^ k) = 1

def IsTripodCoordinateStep (l k : ℕ) (z la : TM K l) : Prop :=
  z ^ (l ^ k) = tM l (GenusZeroFrobeniusCriterion.a3 K) ∧ ∃ p0 p1 pi : Option (HE.Cl K), IsKummerCoverCusp l k p0 ∧ IsKummerCoverCusp l k p1 ∧
    IsKummerCoverCusp l k pi ∧ p0 ≠ p1 ∧ p0 ≠ pi ∧ p1 ≠ pi ∧ ∃ c : HE.Cl K, moebiusPoint p0 pi p1 = some c ∧
    (la : AlgebraicClosure (RatFunc (HE.Cl K))) =
      moebiusCoordinate p0 pi (z : AlgebraicClosure (RatFunc (HE.Cl K))) / algebraMap (HE.Cl K) _ c

def Stab {l : ℕ} (la : TM K l) : Subgroup (TripodPairGroup K l) where
  carrier := {e | e.1.2 la = la}
  one_mem' := rfl
  mul_mem' := fun {x y} hx hy => by
    show x.1.2 (y.1.2 la) = la
    rw [show y.1.2 la = la from hy]
    exact hx
  inv_mem' := fun {x} hx => by
    show x.1.2.symm la = la
    rw [RingEquiv.symm_apply_eq]
    exact hx.symm

def IoP {l : ℕ} (la : TM K l) (io : TM K l →+* TM K l) (rs : Stab la →* TripodPairGroup K l) : Prop :=
  (∀ c : HE.Cl K, io (cM l (GenusZeroFrobeniusCriterion.a3 K) c) = cM l (GenusZeroFrobeniusCriterion.a3 K) c) ∧ io (tM l (GenusZeroFrobeniusCriterion.a3 K)) = la ∧
  Continuous rs ∧ (∀ e : Stab la, Tpi K l (rs e) = Tpi K l e) ∧
  (∀ (e : Stab la) (x : TM K l), io ((rs e).1.2 x) = (e : TripodPairGroup K l).1.2 (io x)) ∧
  ∀ f ∈ (Tpi K l).ker, ∃ e : Stab la, Tpi K l e = 1 ∧ rs e = f

def stepRestrictedSection {l : ℕ} {la : TM K l} (rs : Stab la →* TripodPairGroup K l) {W W1 : Subgroup (HE.GK K)}
    (s : W →* TripodPairGroup K l) (hle : W1 ≤ W) (hf : ∀ g : W1, s (Subgroup.inclusion hle g) ∈ Stab la) :
    W1 →* TripodPairGroup K l :=
  rs.comp ((s.comp (Subgroup.inclusion hle)).codRestrict (Stab la) hf)

end Fin0St

open Fin0St Fin0 HR GenusZeroSpecialisation MoebiusChainField

end G
end PadicSections
