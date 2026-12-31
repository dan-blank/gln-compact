import Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Mathlib
section
open WeierstrassCurve
noncomputable section
namespace TotallyRealModularity.QuadraticTwistPoints
variable {κ : Type} [Field κ]

def cu (a₂ a₄ a₆ x : κ) : κ := x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆

lemma eqn_iff (a₂ a₄ a₆ x y : κ) :
    (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).toAffine.Equation x y ↔ y ^ 2 = cu a₂ a₄ a₆ x := by
  rw [Affine.equation_iff]
  simp [cu]

def ofSol (a₂ a₄ a₆ : κ) [(⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).IsElliptic] :
    Option {p : κ × κ // p.2 ^ 2 = cu a₂ a₄ a₆ p.1} →
      (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).toAffine.Point
  | none => .zero
  | some p => .some p.1.1 p.1.2 ((Affine.equation_iff_nonsingular (W := (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ))).mp
      ((eqn_iff _ _ _ _ _).mpr p.2))

def ptEquiv (a₂ a₄ a₆ : κ) [(⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).IsElliptic] :
    (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).toAffine.Point ≃
      Option {p : κ × κ // p.2 ^ 2 = cu a₂ a₄ a₆ p.1} where
  toFun
    | .zero => none
    | @Affine.Point.some _ _ _ x y h => some ⟨(x, y), (eqn_iff _ _ _ _ _).mp h.1⟩
  invFun := ofSol a₂ a₄ a₆
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl

theorem card_pts [Fintype κ] [DecidableEq κ] (a₂ a₄ a₆ : κ) (h2 : (2 : κ) ≠ 0) (hΔ : (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).Δ ≠ 0) :
    (Nat.card (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).toAffine.Point : ℤ) =
      Fintype.card κ + 1 + ∑ x : κ, quadraticChar κ (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) := by
  classical
  have : (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).IsElliptic := ⟨(isUnit_iff_ne_zero.mpr hΔ)⟩
  have hc : ringChar κ ≠ 2 := fun h => h2 (by
    have h0 := ringChar.Nat.cast_ringChar (R := κ)
    rw [h] at h0
    exact_mod_cast h0)
  have e1 : {p : κ × κ // p.2 ^ 2 = cu a₂ a₄ a₆ p.1} ≃ Σ x : κ, {y : κ // y ^ 2 = cu a₂ a₄ a₆ x} :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h3 : ∀ x : κ, (Nat.card {y : κ // y ^ 2 = cu a₂ a₄ a₆ x} : ℤ) = quadraticChar κ (cu a₂ a₄ a₆ x) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hc, Set.toFinset_card, Nat.card_eq_fintype_card]
    congr 1
  rw [Nat.card_congr (ptEquiv a₂ a₄ a₆), Finite.card_option, Nat.card_congr e1, Nat.card_sigma]
  push_cast
  simp only [h3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp only [cu]
  ring

end TotallyRealModularity.QuadraticTwistPoints
end
end
