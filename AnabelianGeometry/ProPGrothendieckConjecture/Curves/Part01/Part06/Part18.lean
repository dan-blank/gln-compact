import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part16

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.C (val_mul_lt_of_le_one_of_lt mul_deriv_div_mem_and_val_le val_mul_deriv_div_sub_lt_one val_prime_eq_norm exists_val_smul_eq_one val_sub_pow_le_val_prime_of_nearly_regular_root exists_root_mod_p_level_succ val_normalForm_quotient_sub_lt_one val_pow_sub_self_sub_lt_one_of_one_add_smul_pow exists_seq_pow_eq_neg_prime_mul val_inv_smul_div_sub_div_lt_one)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F}
  {W : ValuationSubring F} {R : Subring F} {u a b f g G y : F} {ε ζ : Qb p}
variable (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include na vc
theorem val_sub_pow_le_of_nearly_regular_root {r : ℝ} (hr : v p ≤ r) (r1 : r < 1) (pt : IsSpecialFibrePoint₂ p v W) (h : IsSmoothWithCoordinate v D L u) (rc : ∀ c, algebraMap (Qb p) F c ∈ R) (rw : ∀ a ∈ R, a ∈ L → v a ≤ 1 → a ∈ W) (mG : G ∈ R) (lG : G ∈ L) (lb : b ∈ L) (vb : v b ≤ 1) (e : v (G - b ^ p) ≤ r)
    (ma : a ∈ R) (la : a ∈ L) (k : ∀ c : Qb p, c • (b - a) ∈ W → v (c • (b - a)) < 1) : v a ≤ 1 ∧ v (b - a) < 1 ∧ v (G - a ^ p) ≤ r := by
  have rs : ∀ (c : Qb p) {x}, x ∈ R → c • x ∈ R := fun c x m => Algebra.smul_def c x ▸ mul_mem (rc c) m
  have va : v a ≤ 1 := not_lt.1 fun l => by
    obtain ⟨c, o⟩ := exists_val_smul_eq_one vc h la (v.pos_iff.1 (one_pos.trans l))
    have q : v (c • b) < 1 := by
      rw [abv_smul_eq_norm_mul vc] at o ⊢
      nlinarith [norm_nonneg c, v.nonneg b]
    have := abv_sub_lt_of_lt_of_lt na q (k c (smul_sub c b a ▸ sub_mem (pt.2.1 _ q) (rw _ (rs c ma) (L.smul_mem la) o.le)))
    rw [smul_sub, sub_sub_cancel] at this
    exact this.ne o
  have f : v (G - a ^ p - (b - a) ^ p) ≤ r := by
    convert abv_add_le_of_le_of_le na e ((abv_add_pow_sub_pow_sub_pow_le_abv_prime na hp.out va (abv_sub_le_of_le_of_le na vb va)).trans hr) using 2
    rw [add_sub_cancel]; ring
  have g : v ((b - a) ^ p) ≤ r := not_lt.1 fun l => by
    obtain ⟨c, o⟩ := exists_val_smul_eq_one vc h (sub_mem lb la) fun z => ((v.nonneg _).trans hr).not_gt (by simpa [z, hp.out.ne_zero] using l)
    have o' : v (c ^ p • (b - a) ^ p) = 1 := by rw [← smul_pow, map_pow, o, one_pow]
    have q : v (c ^ p • (G - a ^ p - (b - a) ^ p)) < 1 := by
      rw [← o', abv_smul_eq_norm_mul vc, abv_smul_eq_norm_mul vc]
      exact mul_lt_mul_of_pos_left (f.trans_lt l) (norm_pos_iff.2 fun z => by simp [z] at o')
    have := sub_mem (rw _ (rs (c ^ p) (sub_mem mG (pow_mem ma p))) (L.smul_mem (sub_mem lG (pow_mem la p))) (by simpa [smul_sub] using abv_add_le_of_le_of_le na q.le o'.le)) (pt.2.1 _ q)
    rw [← smul_sub, sub_sub_cancel, ← smul_pow, ← W.valuation_le_one_iff, map_pow, pow_le_one_iff hp.out.ne_zero, W.valuation_le_one_iff] at this
    exact (k c this).ne o
  refine ⟨va, lt_of_pow_lt_pow_left₀ p zero_le_one ?_, by simpa using abv_add_le_of_le_of_le na f g⟩
  rw [← map_pow, one_pow]
  exact g.trans_lt r1
theorem val_smul_lt_one_and_val_one_add_smul_eq_one (e1 : ‖ε‖ < 1) (vG : v G ≤ 1) : v (ε • G) < 1 ∧ v (1 + ε • G) = 1 := by
  have x1 : v (ε • G) < 1 := by rw [Algebra.smul_def, mul_comm]; exact val_mul_lt_of_le_one_of_lt vG (vc ε ▸ e1)
  exact ⟨x1, (abv_eq_of_abv_sub_lt₂ na (by simpa using x1)).trans v.map_one⟩
end ProPGrothendieck.CurveTowers.A.P
