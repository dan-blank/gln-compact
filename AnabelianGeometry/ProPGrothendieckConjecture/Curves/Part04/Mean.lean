import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.CharacterRootsTransfer
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative Subgroup
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}
theorem abv_prime_mul_lt_one_of_primitiveRoot (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {ζ : Qb p} (z : IsPrimitiveRoot ζ (p ^ 1)) {a : F} (h : ‖ζ - 1‖ ^ p * v a ^ 2 < 1) : v (p * a) < 1 := by
  rw [map_mul, ← map_natCast (algebraMap (Qb p) F), cv, ← sq_lt_one_iff₀ (by positivity), mul_pow]
  exact (mul_le_mul_of_nonneg_right (g2_nz (by simpa using z)).2 (sq_nonneg _)).trans_lt h
theorem g2_v1 (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {ζ : Qb p} (z : IsPrimitiveRoot ζ (p ^ 1)) : v p < 1 := by
  simpa using abv_prime_mul_lt_one_of_primitiveRoot cv z (a := 1) (by simpa using pow_lt_one₀ (norm_nonneg _) (g2_nz (by simpa using z)).1 (Fact.out : p.Prime).ne_zero)
theorem abv_mul_logDeriv_le_abv_mul_deriv {D : Derivation (Qb p) F F} {L s a} (h : IsSmoothWithCoordinate v D L s) (m : a ∈ L) (c : F) : v (c * (D a / a)) ≤ v (c * D s) := by
  rw [map_mul, map_mul, map_div₀]
  exact mul_le_mul_of_nonneg_left (div_le_of_le_mul₀ (v.nonneg _) (v.nonneg _) (mul_comm (v a) _ ▸ (h.2.2.2.2 a m).2)) (v.nonneg _)
end
end ProPGrothendieck.CurveTowers.F
