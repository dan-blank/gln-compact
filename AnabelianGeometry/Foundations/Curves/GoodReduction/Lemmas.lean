import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G
namespace PlaceFrobeniusOrbits

open B CurveWithGaloisAction

theorem frEx (p : ℕ) [Fact p.Prime] {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [CharP K p]
    (hK : B.IsFunField ka K) (s : ValuationSubring (HE.Cl K)) (hs : s ≠ ⊤) :
    ∃ d : ℕ, HE.DegIs p s d ∧ ∃ g : HE.GK K, HE.Fr p g s d := by
  have := finite_residueField_below hK s hs
  set R := IsLocalRing.ResidueField (HE.below s)
  have hpA : ((p : ℕ) : HE.below s) = 0 := by
    apply Subtype.ext
    rw [SubringClass.coe_natCast, ZeroMemClass.coe_zero]
    exact CharP.cast_eq_zero K p
  have : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (IsLocalRing.residue (HE.below s)), hpA, map_zero])
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨d, -, hd⟩ := FiniteField.card R p
  obtain ⟨g, hstab, hfr⟩ := exists_frobenius_algClosure_pow_card s 1
  refine ⟨d, ?_, g, d.pos, hstab, fun a ha => ?_⟩
  · show Nat.card R = p ^ (d : ℕ)
    rw [Nat.card_eq_fintype_card, hd]
  · have h := hfr a ha
    rwa [pow_one, Nat.card_eq_fintype_card, hd] at h

theorem iter_eq {K L : Type} [Field K] [Field L] {mA : HE.GK K → L ≃+* L}
    (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) (g₁ : HE.GK K) (x : L) (m : ℕ) :
    (⇑(mA g₁))^[m] x = mA (g₁ ^ m) x := by
  induction m with
  | zero => simp [CurveWithGaloisAction.action_one_apply_of_mul₃ hm]
  | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ', hm]

theorem orbit_fin {K L : Type} [Field K] [Field L] {mA : HE.GK K → L ≃+* L}
    (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) (ho : ∀ x : L, IsOpen {g₁ : HE.GK K | mA g₁ x = x})
    (g₁ : HE.GK K) (x : L) : {y | ∃ m : ℕ, (⇑(mA g₁))^[m] x = y}.Finite := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  let H : Subgroup (HE.GK K) :=
    { carrier := {g | mA g x = x}
      one_mem' := CurveWithGaloisAction.action_one_apply_of_mul₃ hm x
      mul_mem' := fun {a b} ha hb => by
        show mA (a * b) x = x
        rw [hm]; rw [show mA b x = x from hb]; exact ha
      inv_mem' := fun {a} ha => by
        show mA a⁻¹ x = x
        have h := hm a a⁻¹ x
        rw [mul_inv_cancel, CurveWithGaloisAction.action_one_apply_of_mul₃ hm] at h
        have ha' : mA a x = x := ha
        exact (mA a).injective (h.symm.trans ha'.symm) }
  have hH : IsOpen (H : Set (HE.GK K)) := ho x
  have : Finite (HE.GK K ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  let f : HE.GK K ⧸ H → L := fun q => Quotient.liftOn' q (fun g => mA g x) (fun a b hab => by
    have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have h1 : mA (a⁻¹ * b) x = x := hab'
    show mA a x = mA b x
    rw [show b = a * (a⁻¹ * b) by group, hm, h1])
  refine (Set.finite_range f).subset ?_
  rintro y ⟨m, rfl⟩
  exact ⟨QuotientGroup.mk (g₁ ^ m), by rw [iter_eq hm]; exact QuotientGroup.quotient_liftOn_mk _ _ _⟩

end PlaceFrobeniusOrbits
end G
end PadicSections
