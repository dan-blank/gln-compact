import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part38
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Subgroup
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.CurveTowers.T.B (mem_Lk_iff isOpen_Lk)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p}
variable {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
include na cv
theorem exists_kummerRoot_normalForm (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O : OpenSubgroup Y.Q} {e : O.toSubgroup →* Multiplicative ℤ_[p]} {s ξ} {ρ : ℝ} (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af O) s) (l : IsLeadApproximation T v D ζ e ξ (v ξ)) (h : v ξ = ρ * v (D s)) (lo : ‖ζ 1 - 1‖ < ρ) :
    ∃ y, Km T ζ e 1 y ∧ v y = 1 ∧ v (y ^ p - 1) ≤ ρ ∧ IsLeadApproximation T v D ζ e (p * D y / y) (v (p * D y / y)) ∧ HasSameLeadingTerm₂ v (p * D y / y) ξ := by
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  have ⟨π0, π1⟩ := norm_sub_one_pos_and_lt_one z1
  have s0 := v.pos sm.2.2.2.1
  have fx1 : ∀ {y}, Km T ζ e 1 y → y ^ p ∈ fx (Qb p) T.af O := fun k => (tower_mem_fixedField_iff T _ _).2 fun d o => by rw [map_pow, k.2 ⟨d, o⟩, _root_.smul_pow, pow_right_comm, z1.pow_eq_one, one_pow, one_smul]
  obtain ⟨w, k⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z O e l.1 1
  obtain ⟨g, m, G, mG, η, f, G1, c⟩ := kummerNormalForm_of s0_holds p _ v D _ Y.odd na cv s _ sm z1 _ (fx1 k) (pow_ne_zero p k.1)
  have g0 : g ≠ 0 := fun o => pow_ne_zero p k.1 (by rw [f, o, zero_pow hp.1.ne_zero, zero_mul])
  obtain ⟨y, k, f⟩ : ∃ y, Km T ζ e 1 y ∧ y ^ p = 1 + η ^ p • G := ⟨w / g, ⟨div_ne_zero k.1 g0, fun d => by rw [map_div₀, k.2, (tower_mem_fixedField_iff T _ _).1 m d d.2, smul_div_assoc]⟩, by rw [div_pow, f, mul_div_cancel_left₀ _ (pow_ne_zero p g0)]⟩
  have vp : v (p ^ 1 * D s) < v ξ := by
    obtain ⟨κ, a, b, -⟩ := exists_smul_p_eq_pow_smul_abv_eq_one na cv z1
    replace a := congrArg v a
    rw [abv_smul_eq_norm_mul cv, abv_smul_eq_norm_mul cv, b, mul_one, norm_pow, ← mul_pow_sub_one hp.1.ne_zero] at a
    rw [pow_one, map_mul, h, mul_left_cancel₀ π0.ne' a]
    exact mul_lt_mul_of_pos_right ((pow_le_of_le_one π0.le π1.le (Nat.sub_ne_zero_of_lt hp.1.one_lt)).trans_lt lo) s0
  have r : HasSameLeadingTerm₂ v (p * D y / y) ξ := by simpa only [pow_one, HasSameLeadingTerm₂] using abv_logDeriv_kummerRoot_sub_lead_lt na cv z sm l k vp
  have b : v (y ^ p - 1) ≤ ‖η‖ ^ p := by rw [f, add_sub_cancel_left, abv_smul_eq_norm_mul cv, norm_pow]; exact mul_le_of_le_one_right (by positivity) G1
  suffices v (y ^ p) = 1 ∧ ‖η‖ ^ p ≤ ρ from ⟨y, k, (pow_eq_one_iff_of_nonneg (v.nonneg y) hp.1.ne_zero).1 (v.map_pow _ _ ▸ this.1), b.trans this.2,
    by simpa only [pow_one] using ((K.lu_holds₂ p Y T v D ζ O s na cv z sm).2.2.2 e 1 l.1).2 _ y k (vp.trans_eq (r.eq na).symm), r⟩
  obtain rfl | ⟨-, c, d⟩ := c
  · exact ⟨g2_one na (b.trans_lt (pow_lt_one₀ π0.le π1 hp.1.ne_zero)) v.map_one, ((pow_le_of_le_one π0.le π1.le hp.1.ne_zero).trans_lt lo).le⟩
  have y1 : v (y ^ p) ≤ 1 := K.absoluteValue_le_of_sub_le na (b.trans (pow_le_one₀ (norm_nonneg _) c)) v.map_one.le
  have r1 : ρ ≤ 1 := le_of_mul_le_mul_right (by rw [← h, ← r.eq na, one_mul]; exact K.absoluteValue_logDeriv_le_of_pow_mem sm hp.1.ne_zero (fx1 k)) s0
  have : ‖η‖ ^ p = ρ * v (y ^ p) := mul_right_cancel₀ s0.ne' (by
    rw [mul_right_comm, ← h, ← r.eq na, ← K.m2_dp D y hp.1.ne_zero, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero p k.1), f, map_add, D.map_one_eq_zero, zero_add, D.map_smul, abv_smul_eq_norm_mul cv, norm_pow,
      (((s0_holds p _ v D _ Y.odd na cv s sm).2 G mG).2.1 G1).1 d])
  have r0 := (π0.trans lo).le
  exact ⟨y1.eq_of_not_lt fun o => o.ne (g2_one na (b.trans_lt (this.trans_lt (mul_lt_one_of_nonneg_of_lt_one_right r1 (v.nonneg _) o))) v.map_one), this.trans_le (mul_le_of_le_one_right r0 y1)⟩
end ProPGrothendieck.CurveTowers.W
