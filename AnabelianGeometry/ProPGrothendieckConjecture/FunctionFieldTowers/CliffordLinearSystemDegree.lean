import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.Clifford

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]

theorem cliffordBound_holds : CliffordBound k := by
  intro M _ _ n m f hn hm hf hadj hD
  obtain ⟨_, _, _, rfl⟩ := hn
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rcases Nat.eq_zero_or_pos (dm k (WW (linearSystemDivisor k f))) with h0 | h0
  · have h1 := succ_le_dim_baseDivisor_of_linearIndependent f hf
    have h2 := deg_linearSystemDivisor (k := k) f
    have h3 := (riemannRochTheorem_holds k M (linearSystemDivisor k f)).2.2.1
    push_cast at hD
    omega
  · rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub, gt_iff_lt, dim_riemannRoch_pos_iff] at h0
    obtain ⟨u, hu, hV⟩ := h0
    have hu' : u⁻¹ ≠ 0 := inv_ne_zero hu
    refine (ClosedSurfaceTowers.TowerLevelForms.cliffordRegularForms_holds k M (r + 1) (fun i => f i / u⁻¹) hm ?_ (fun i => Or.inr fun V => ?_) ?_ ?_).1.le
    · have := hf.map' (LinearMap.mulRight k u) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hu))
      simp only [div_inv_eq_mul]
      exact this
    · have a1 := hV V
      have a2 := iInf_ord_le_ord V f i
      rw [Finsupp.sub_apply, form_divisor_apply_eq_formOrder, baseDivisor_apply_eq_neg_iInf_ord] at a1
      rw [div_inv_eq_mul, ordw_mul_eq_ord_add_ordw V (hf.ne_zero i) hu, ordw_eq_ord_add_ordw_one V hu]
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    · simpa only [div_div_div_cancel_right₀ hu'] using hadj
    · rw [sysDeg_div_eq f hf.ne_zero hu']
      exact hD

end ProPGrothendieck
