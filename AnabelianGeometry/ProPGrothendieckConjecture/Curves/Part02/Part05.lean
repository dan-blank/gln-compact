import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part20
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise

theorem c3_hs {K : Type} [NormedField K] [CompleteSpace K] {c r : ℕ → K} {t : K} {M : ℝ} (t1 : ‖t‖ < 1) (hc : ∀ n, ‖c n‖ ≤ M) (hr : ∀ n, ‖r n‖ ≤ M) (e : ∀ n, r n = c n + t * r (n + 1)) :
    HasSum (fun n => c n * t ^ n) (r 0) := by
  have k : ∀ n, r 0 - ∑ j ∈ Finset.range n, c j * t ^ j = r n * t ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← sub_sub, ih, e n]; ring
  have b : ∀ {a : K} n, ‖a‖ ≤ M → ‖a * t ^ n‖ ≤ M * ‖t‖ ^ n := fun n h => by rw [norm_mul, norm_pow]; gcongr
  refine (hasSum_iff_tendsto_nat_of_summable_norm (((summable_geometric_of_lt_one (norm_nonneg t) t1).mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => b n (hc n))).2
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg t) t1).const_mul M)))
  rw [norm_sub_rev, k]
  exact b n (hr n)

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (W : ValuationSubring F) (R : Subring F)
structure c3H (z : F → ℂ_[p]) : Prop where
  cm : ∀ c : Qb p, algebraMap _ F c ∈ R
  cs : ∀ c : Qb p, z (algebraMap _ _ c) = c
  ad : ∀ {a b}, a ∈ R → b ∈ R → z (a + b) = z a + z b
  mu : ∀ {a b}, a ∈ R → b ∈ R → z (a * b) = z a * z b
  le : ∀ {a}, a ∈ R → ‖z a‖ ≤ v a
variable {v W R} {z : F → ℂ_[p]} {a b w : F}
namespace c3H
variable (H : c3H v R z)
include H
theorem nat (n : ℕ) : z n = n := by simpa using H.cs n
theorem one : z 1 = 1 := by simpa using H.nat 1
theorem sub (m : a ∈ R) (m' : b ∈ R) : z (a - b) = z a - z b := by rw [eq_sub_iff_add_eq, ← H.ad (sub_mem m m') m', sub_add_cancel]
theorem pow (m : a ∈ R) (n : ℕ) : z (a ^ n) = z a ^ n := by
  induction n with
  | zero => simp [H.one]
  | succ n ih => rw [pow_succ, H.mu (pow_mem m n) m, ih, pow_succ]
variable {r : ℕ → F} {c : ℕ → Qb p} (mw : w ∈ R) (mr : ∀ n, r n ∈ R) (e : ∀ n, r n = algebraMap _ F (c n) + w * r (n + 1))
include mw mr e
theorem stp (n : ℕ) : z (r n) = c n + z w * z (r (n + 1)) := by rw [e n, H.ad (H.cm _) (mul_mem mw (mr _)), H.mu mw (mr _), H.cs]
theorem remainder_and_coeff_le (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (w1 : v w = 1) (w0 : z w = 0) (n : ℕ) : v (r n) ≤ v (r 0) ∧ ‖c n‖ ≤ v (r 0) := by
  have k : ∀ n, ‖c n‖ ≤ v (r n) := fun n => by simpa [H.stp mw mr e n, w0, PadicComplex.norm_extends] using H.le (mr n)
  refine (fun h => ⟨h, (k n).trans h⟩) ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    have := abv_sub_le_of_le_of_le na le_rfl ((vc _).trans_le (k n))
    rw [sub_eq_iff_eq_add'.2 (e n), map_mul, w1, one_mul] at this
    exact this.trans ih
theorem sum {M : ℝ} (w1 : ‖z w‖ < 1) (h : ∀ n, v (r n) ≤ M ∧ ‖c n‖ ≤ M) : HasSum (fun n => (c n : ℂ_[p]) * z w ^ n) (z (r 0)) :=
  c3_hs (r := fun n => z (r n)) w1 (fun n => (PadicComplex.norm_extends p _).trans_le (h n).2) (fun n => (H.le (mr n)).trans (h n).1) (H.stp mw mr e)
end c3H
variable (K : Set (Qb p)) (w) in
def isClosedUnderDivisionWithRemainder (G : Set F) : Prop := ∀ g ∈ G, ∃ c ∈ K, ∃ g' ∈ G, g = algebraMap _ F c + w * g'
theorem c3_seq {K : Set (Qb p)} {G : Set F} (h : isClosedUnderDivisionWithRemainder w K G) (m : a ∈ G) : ∃ (r : ℕ → F) (c : ℕ → Qb p), r 0 = a ∧ ∀ n, r n ∈ G ∧ c n ∈ K ∧ r n = algebraMap _ F (c n) + w * r (n + 1) := by
  choose! c hc g hg e using h
  have : ∀ n, g^[n] a ∈ G := fun n => by
    induction n with
    | zero => exact m
    | succ n ih => rw [Function.iterate_succ_apply']; exact hg _ ih
  exact ⟨fun n => g^[n] a, fun n => c (g^[n] a), rfl, fun n => ⟨this n, hc _ (this n), by simp only [Function.iterate_succ_apply']; exact e _ (this n)⟩⟩
theorem c3_cl (K : Subfield (Qb p)) {G : Set F} (hK : ∀ c ∈ K, algebraMap _ F c ∈ G) (h : ∀ g ∈ G, ∃ c ∈ K, ∃ g' ∈ Subring.closure G, g = algebraMap _ F c + w * g') : isClosedUnderDivisionWithRemainder w (K : Set (Qb p)) (Subring.closure G) := fun g m => by
  induction m using Subring.closure_induction with
  | mem g m => exact h g m
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  | neg _ _ i => obtain ⟨c, m, g, m', rfl⟩ := i; exact ⟨_, neg_mem m, _, neg_mem m', by rw [map_neg]; ring⟩
  | add _ _ _ _ i j => obtain ⟨c, m, g, m', rfl⟩ := i; obtain ⟨d, n, k, n', rfl⟩ := j; exact ⟨_, add_mem m n, _, add_mem m' n', by rw [map_add]; ring⟩
  | mul _ _ _ o i j =>
    obtain ⟨c, m, g, m', rfl⟩ := i
    obtain ⟨d, n, k, n', rfl⟩ := j
    exact ⟨_, mul_mem m n, _, add_mem (mul_mem m' o) (mul_mem (Subring.subset_closure (hK c m)) n'), by rw [map_mul]; ring⟩
end ProPGrothendieck.CurveTowers.C
