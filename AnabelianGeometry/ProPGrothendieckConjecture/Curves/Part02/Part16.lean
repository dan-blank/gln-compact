import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part17

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem val_inv_smul_div_sub_div_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {ϖ : Qb p} (o : ϖ ≠ 0) (l : ‖ϖ‖ < 1) {a b f : F} (h : v (a - ϖ • b) ≤ ‖ϖ‖ ^ 2 * v f) :
    v (ϖ⁻¹ • a / f - b / f) < 1 := by
  rw [← sub_div, ← inv_smul_smul₀ o b, ← smul_sub, map_div₀, abv_smul_eq_norm_mul vc, norm_inv]
  refine (div_le_of_le_mul₀ (v.nonneg _) (norm_nonneg _) ?_).trans_lt l
  rwa [inv_mul_le_iff₀ (norm_pos_iff.2 o), ← mul_assoc, ← sq]
end ProPGrothendieck.CurveTowers.C
