import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.GenericRelationBounds

section SimplexConeIntegral

variable {K : Type} [Field K]

noncomputable def ival (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ := (v x).untopD 0

theorem valuation_eq_coe_intVal (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    v x = (ival v x : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx)
  rw [ival, ← hn, WithTop.untopD_coe]

theorem intVal_mul (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ival v (x * y) = ival v x + ival v y := by
  have h := v.map_mul x y
  rw [valuation_eq_coe_intVal v hx, valuation_eq_coe_intVal v hy, valuation_eq_coe_intVal v (mul_ne_zero hx hy)] at h
  exact_mod_cast h

theorem intVal_one (v : AddValuation K (WithTop ℤ)) : ival v 1 = 0 := by
  have h := valuation_eq_coe_intVal v one_ne_zero
  rw [AddValuation.map_one] at h
  exact_mod_cast h.symm

theorem intVal_inv (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    ival v x⁻¹ = - ival v x := by
  have h := intVal_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, intVal_one] at h
  omega

theorem intVal_pow (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    ival v (x ^ n) = n * ival v x := by
  induction n with
  | zero => simp [intVal_one]
  | succ n ih =>
    rw [pow_succ, intVal_mul v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem intVal_div (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ival v (x / y) = ival v x - ival v y := by
  rw [div_eq_mul_inv, intVal_mul v hx (inv_ne_zero hy), intVal_inv v hy]
  ring

theorem intVal_eq_one_of_valuation_eq_one (v : AddValuation K (WithTop ℤ)) {π : K} (h : v π = 1) :
    π ≠ 0 ∧ ival v π = 1 := by
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at h
    exact WithTop.top_ne_coe h
  refine ⟨hπ, ?_⟩
  have e := valuation_eq_coe_intVal v hπ
  rw [h] at e
  exact_mod_cast e.symm

theorem val_eq_of_le (v1 v2 : AddValuation K (WithTop ℤ)) (π1 π2 : K) (h1 : v1 π1 = 1)
    (h2 : v2 π2 = 1) (H : ∀ a : K, 0 ≤ v2 a → 0 ≤ v1 a) : v1 = v2 := by
  obtain ⟨hπ1, e1⟩ := intVal_eq_one_of_valuation_eq_one v1 h1
  obtain ⟨hπ2, e2⟩ := intVal_eq_one_of_valuation_eq_one v2 h2
  have H' : ∀ a : K, a ≠ 0 → 0 ≤ ival v2 a → 0 ≤ ival v1 a := by
    intro a ha h
    have := H a (by rw [valuation_eq_coe_intVal v2 ha]; exact_mod_cast h)
    rw [valuation_eq_coe_intVal v1 ha] at this
    exact_mod_cast this
  have P : ∀ a : K, a ≠ 0 → 0 < ival v1 a → 0 < ival v2 a := by
    intro a ha h
    by_contra hc
    push Not at hc
    have := H' a⁻¹ (inv_ne_zero ha) (by rw [intVal_inv v2 ha]; omega)
    rw [intVal_inv v1 ha] at this
    omega
  have Z : ∀ y : K, y ≠ 0 → ival v2 y = 0 → ival v1 y = 0 := by
    intro y hy h
    have a1 := H' y hy (by omega)
    have a2 := H' y⁻¹ (inv_ne_zero hy) (by rw [intVal_inv v2 hy]; omega)
    rw [intVal_inv v1 hy] at a2
    omega
  have hπi : π2⁻¹ ≠ 0 := inv_ne_zero hπ2
  have hr : 0 < ival v2 π1 := P π1 hπ1 (by omega)
  have hs : 1 ≤ ival v1 π2 := by
    have h0 : 0 ≤ ival v1 π2 := H' π2 hπ2 (by omega)
    by_contra hc
    have hz : ival v1 π2 = 0 := by omega
    have hx0 : π1 * π2⁻¹ ^ ((ival v2 π1).toNat + 1) ≠ 0 := mul_ne_zero hπ1 (pow_ne_zero _ hπi)
    have hpos : 0 < ival v1 (π1 * π2⁻¹ ^ ((ival v2 π1).toNat + 1)) := by
      rw [intVal_mul v1 hπ1 (pow_ne_zero _ hπi), intVal_pow v1 hπi, intVal_inv v1 hπ2, e1, hz]
      simp
    have h3 := P _ hx0 hpos
    rw [intVal_mul v2 hπ1 (pow_ne_zero _ hπi), intVal_pow v2 hπi, intVal_inv v2 hπ2, e2] at h3
    have h4 : ((ival v2 π1).toNat : ℤ) = ival v2 π1 := Int.toNat_of_nonneg hr.le
    push_cast at h3
    omega
  have key : ∀ x : K, x ≠ 0 → ival v1 x = ival v2 x * ival v1 π2 := by
    intro x hx
    rcases le_or_gt 0 (ival v2 x) with hk | hk
    · have hy : x * π2⁻¹ ^ (ival v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hπi)
      have h4 : ((ival v2 x).toNat : ℤ) = ival v2 x := Int.toNat_of_nonneg hk
      have := Z _ hy (by rw [intVal_mul v2 hx (pow_ne_zero _ hπi), intVal_pow v2 hπi, intVal_inv v2 hπ2, e2, h4]; ring)
      rw [intVal_mul v1 hx (pow_ne_zero _ hπi), intVal_pow v1 hπi, intVal_inv v1 hπ2, h4] at this
      linarith
    · have hy : x * π2 ^ (-ival v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hπ2)
      have h4 : ((-ival v2 x).toNat : ℤ) = -ival v2 x := Int.toNat_of_nonneg (by omega)
      have := Z _ hy (by rw [intVal_mul v2 hx (pow_ne_zero _ hπ2), intVal_pow v2 hπ2, e2, h4]; ring)
      rw [intVal_mul v1 hx (pow_ne_zero _ hπ2), intVal_pow v1 hπ2, h4] at this
      linarith
  have hs1 : ival v1 π2 = 1 := by
    have := key π1 hπ1
    rw [e1] at this
    nlinarith
  refine AddValuation.ext fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [valuation_eq_coe_intVal v1 hx, valuation_eq_coe_intVal v2 hx, key x hx, hs1, mul_one]

theorem exists_sep (v1 v2 : AddValuation K (WithTop ℤ)) (π1 π2 : K) (h1 : v1 π1 = 1)
    (h2 : v2 π2 = 1) (hne : v1 ≠ v2) : ∃ x : K, x ≠ 0 ∧ ival v1 x < 0 ∧ 0 < ival v2 x := by
  have A : ∃ a : K, 0 ≤ v2 a ∧ v1 a < 0 := by
    by_contra hc
    push Not at hc
    exact hne (val_eq_of_le v1 v2 π1 π2 h1 h2 hc)
  have B : ∃ b : K, 0 ≤ v1 b ∧ v2 b < 0 := by
    by_contra hc
    push Not at hc
    exact hne (val_eq_of_le v2 v1 π2 π1 h2 h1 hc).symm
  obtain ⟨a, ha2, ha1⟩ := A
  obtain ⟨b, hb1, hb2⟩ := B
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha1
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb2
  rw [valuation_eq_coe_intVal v2 ha0] at ha2
  rw [valuation_eq_coe_intVal v1 ha0] at ha1
  rw [valuation_eq_coe_intVal v1 hb0] at hb1
  rw [valuation_eq_coe_intVal v2 hb0] at hb2
  norm_cast at ha2 ha1 hb1 hb2
  refine ⟨a / b, div_ne_zero ha0 hb0, ?_, ?_⟩ <;> rw [intVal_div _ ha0 hb0] <;> omega

end SimplexConeIntegral

end IsogenyEstimate.X.GenericRelationBounds
