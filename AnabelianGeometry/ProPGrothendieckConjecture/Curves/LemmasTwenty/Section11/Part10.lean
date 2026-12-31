import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part14
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Mean

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative Subgroup Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] (v : AbsoluteValue F ℝ) (r c : ℝ)
def isNearInDegree (n : ℕ) (a b : F) : Prop := v a ≤ r ^ n ∧ v b ≤ r ^ n ∧ v (a - b) ≤ c * r ^ n
variable {v r c} (na : IsNonarchimedean v) (r0 : 0 ≤ r) (c0 : 0 ≤ c) {n m : ℕ} {a b a' b' : F}
include r0
include c0 in
theorem isNearInDegree_pow_refl (h : v a ≤ r) (n : ℕ) : isNearInDegree v r c n (a ^ n) (a ^ n) :=
  have : v (a ^ n) ≤ r ^ n := by rw [map_pow]; exact pow_le_pow_left₀ (v.nonneg a) h n
  ⟨this, this, by rw [sub_self, map_zero]; positivity⟩
include na
theorem m2_of' (c1 : c ≤ 1) (h : v b ≤ r ^ n) (k : v (a - b) ≤ c * r ^ n) : isNearInDegree v r c n a b :=
  ⟨by simpa using abv_add_le_of_le_of_le na (k.trans (mul_le_of_le_one_left (pow_nonneg r0 n) c1)) h, h, k⟩
omit r0 in
theorem m2_tr (h : isNearInDegree v r c n a b) (k : isNearInDegree v r c n b a') : isNearInDegree v r c n a a' := ⟨h.1, k.2.1, by simpa using abv_add_le_of_le_of_le na h.2.2 k.2.2⟩
theorem m2_mu (h : isNearInDegree v r c n a b) (k : isNearInDegree v r c m a' b') : isNearInDegree v r c (n + m) (a * a') (b * b') := by
  have i := pow_nonneg r0 n
  have j := pow_nonneg r0 m
  rw [isNearInDegree, show a * a' - b * b' = a * (a' - b') + b' * (a - b) by ring, pow_add, map_mul, map_mul]
  refine ⟨mul_le_mul h.1 k.1 (v.nonneg _) i, mul_le_mul h.2.1 k.2.1 (v.nonneg _) i, abv_add_le_of_le_of_le na ?_ ?_⟩ <;> rw [map_mul]
  · exact (mul_le_mul h.1 k.2.2 (v.nonneg _) i).trans_eq (by ring)
  · exact (mul_le_mul k.2.1 h.2.2 (v.nonneg _) j).trans_eq (by ring)
include c0 in
theorem isNearInDegree_pow (h : isNearInDegree v r c n a b) (k : ℕ) : isNearInDegree v r c (n * k) (a ^ k) (b ^ k) := by
  induction k with
  | zero => simpa [isNearInDegree] using c0
  | succ k i => rw [pow_succ, pow_succ, mul_add_one]; exact m2_mu na r0 i h
end
theorem m2_dp {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (x : F) {n : ℕ} (h : n ≠ 0) : D (x ^ n) / x ^ n = n * D x / x := by
  by_cases o : x = 0
  · simp [o, h]
  · rw [g2_dp D o, mul_div_assoc]
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p}
  (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {m : ℕ} {y s ξ : T.KK} {r c : ℝ}
theorem absoluteValue_prime_pos_le_half (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) : 0 < v p ∧ v p ≤ 2⁻¹ := by
  rw [s0_nat vc, Padic.norm_p]
  exact ⟨inv_pos.2 (Nat.cast_pos.2 hp.out.pos), inv_anti₀ two_pos (Nat.ofNat_le_cast.2 hp.out.two_le)⟩
theorem absoluteValue_logDeriv_le_of_pow_mem (sm : IsSmoothWithCoordinate v D (fx _ T.af O) s) {n : ℕ} (n0 : n ≠ 0) (h : y ^ n ∈ fx (Qb p) T.af O) : v (n * D y / y) ≤ v (D s) := by
  have := abv_mul_logDeriv_le_abv_mul_deriv sm h 1
  rwa [one_mul, one_mul, m2_dp D y n0] at this
include z
theorem leadApproximation_pow_prime (p0 : 0 < v p) (h : IsLeadApproximation T v D ζ e ξ r) : IsLeadApproximation T v D ζ (e ^ p ^ 1) (p * ξ) (v p * r) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h.2
  refine ⟨h.1.pow _, eventually_atTop.2 ⟨M + 1, fun m o y k => ?_⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show m ≠ 0 by omega)
  rw [show (p : T.KK) ^ (m + 1) * D y / y - p * ξ = p * (p ^ m * D y / y - ξ) by ring, map_mul]
  refine mul_lt_mul_of_pos_left (hM m (by omega) y ⟨k.1, fun d => ?_⟩) p0
  rw [k.2, ← (z m).2, ← pow_mul, g2_ap (z _).1.1]
  rw [toAdd_pow_prime_pow_apply, Nat.cast_mul, pow_one, ← mul_sub, pow_succ']
  exact mul_dvd_mul_left _ (g2_as _ m)
end ProPGrothendieck.CurveTowers.T.K
