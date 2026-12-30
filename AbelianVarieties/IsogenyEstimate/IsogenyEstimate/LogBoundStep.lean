import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument

open Polynomial IntermediateField

noncomputable section

namespace HeightsAndIsogenyEstimateStep

theorem exists_leg {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (E : WeierstrassCurve F)
    [E.IsElliptic] : ∃ (l : F) (Cv : WeierstrassCurve.VariableChange F), Cv • E = Leg l := by
  have hd3 : (X ^ 3 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4) * X ^ 2 +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2) * X +
      Polynomial.C ((E.a₃ ^ 2 + 4 * E.a₆) / 4) : F[X]).degree = 3 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root _ (by rw [hd3]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he1
  have hd2 : (X ^ 2 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4 + e1) * X +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2 + (E.a₁ ^ 2 + 4 * E.a₂) / 4 * e1 + e1 ^ 2) :
      F[X]).degree = 2 := by compute_degree!
  obtain ⟨e2, he2⟩ := IsAlgClosed.exists_root _ (by rw [hd2]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he2
  obtain ⟨e3, he3⟩ : ∃ e3 : F, e3 = -((E.a₁ ^ 2 + 4 * E.a₂) / 4) - e1 - e2 := ⟨_, rfl⟩
  have ha2 : E.a₂ = -(e1 + e2 + e3) - E.a₁ ^ 2 / 4 := by rw [he3]; ring
  have ha4 : E.a₄ = (e1 * e2 + e1 * e3 + e2 * e3) - E.a₁ * E.a₃ / 2 := by
    rw [he3]; linear_combination he2
  have ha6 : E.a₆ = -(e1 * e2 * e3) - E.a₃ ^ 2 / 4 := by
    rw [he3]; linear_combination he1 - e1 * he2
  have hΔ : E.Δ = 16 * ((e1 - e2) * (e1 - e3) * (e2 - e3)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha2, ha4, ha6]
    ring
  have hΔ0 : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have h12 : e2 - e1 ≠ 0 := by
    intro h
    apply hΔ0
    rw [hΔ, show e1 - e2 = -(e2 - e1) by ring, h]
    ring
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e2 - e1) (by norm_num : 0 < 2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h12
    rw [← hu]
    ring
  have he2' : e2 = u ^ 2 + e1 := by rw [hu]; ring
  subst he2'
  refine ⟨(e3 - e1) / u ^ 2, ⟨Units.mk0 u hu0, e1, -E.a₁ / 2, -(E.a₃ + e1 * E.a₁) / 2⟩, ?_⟩
  ext
  · simp only [WeierstrassCurve.variableChange_a₁, Leg]
    ring
  · simp only [WeierstrassCurve.variableChange_a₂, Leg, a2, Units.val_inv_eq_inv_val,
      Units.val_mk0, ha2]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₃, Leg]
    ring
  · simp only [WeierstrassCurve.variableChange_a₄, Leg, Units.val_inv_eq_inv_val,
      Units.val_mk0, ha2, ha4]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₆, Leg, Units.val_inv_eq_inv_val,
      Units.val_mk0, ha2, ha4, ha6]
    field_simp
    ring

end HeightsAndIsogenyEstimateStep

end

end IsogenyEstimate.TranscendenceArgument
