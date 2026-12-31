import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.ReductionToQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.ReductionOfFunctions
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.LimitOfLevels
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.ScaledTestFunction

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical

theorem wi_holds₃ : ProfiniteActionLemma1 := by
  intro p _ G X _ _ _ _ _ _ _ _ _ χ N Z e x m hχ hn hN hk _ hZ hf hx m1 m2 k φ hφ
  obtain ⟨Y, _, _, _, _, _, _, T, t1, t2, t3, t4, φ, rfl⟩ := exists_equivariant_transfer_to_quotient χ hχ N hn hN hk Z hZ hf φ hφ
  obtain ⟨ω, w1, w2⟩ := limitOfLevels_OW_of_LV profiniteActionLemma2_holds p G Y χ hχ t1
  have hm := t3 m m1
  let o : Y → ℤ_[p]ˣ := fun t => ω t * (ω t ^ e)⁻¹
  have ho : Continuous o := w1.mul (w1.pow e).inv
  let r := w0_red _ (Units.continuous_val.comp ho)
  have := measures_MZ_holds p Y (fun k φ => m k (T k (r k * φ))) (x • ·) (χ x) ⟨fun k φ ψ => by simp only [mul_add]; exact hm.1 _ _ _,
    fun k k' θ φ ψ h => hm.2 k k' θ _ _ fun t => (congrArg (r k' t * ·) (h t)).trans (addMonoidHom_toZModPow_mul θ _ _).symm⟩ (continuous_const_smul x) hx (fun k φ => by
      obtain ⟨L, _, _, π, -, -, p3, p4⟩ := profiniteActionLemma2_holds G Y _ _ φ.2
      refine ⟨orderOf (MulAction.toPermHom G L x), orderOf_pos _, fun t => p4 _ _ ?_⟩
      rw [smul_iterate_apply, p3]
      change MulAction.toPermHom G L _ _ = _
      rw [map_pow, pow_orderOf_eq_one]; rfl) (fun k φ ψ h => m2 k _ _ (t2 _ _) (t4 _ _ _ _ _ fun t => by
      change PadicInt.toZModPow k (o t : ℤ_[p]) * ψ t = _ * (PadicInt.toZModPow k (o (x • t) : ℤ_[p]) * φ _)
      rw [h t, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul]
      congr 3
      simp only [o, w2, mul_pow, mul_inv]
      rw [mul_mul_mul_comm, ← mul_assoc, mul_comm (χ x), mul_inv_cancel_left, mul_comm])) k (w0_red _ (Units.continuous_val.comp ho.inv) k * φ)
  rw [← this]
  congr 2
  ext t
  change _ = PadicInt.toZModPow k (o t : ℤ_[p]) * (PadicInt.toZModPow k ((o t)⁻¹ : ℤ_[p]ˣ) * φ _)
  rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
end ProPGrothendieck.CuspidalExtension
