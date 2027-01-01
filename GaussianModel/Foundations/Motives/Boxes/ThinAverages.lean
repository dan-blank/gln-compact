import GaussianModel.Foundations.Motives.Boxes.Flatness
import GaussianModel.Foundations.Motives.Reductions.Order
import GaussianModel.Foundations.Motives.Reductions.FlagDistance

noncomputable section
namespace GaussianFoundations.Motives.Boxes
open GaussianFoundations.Flag MeasureTheory Set Filter Real
open Integers (PrimePlace placesOver window mem_primesIn)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Readings L ℓ Digit} (M : Lead R) (S : System ℓ r)

theorem sqTail_le {y : L.SubspaceFlag} {c b : ℝ} (h : y.MomentLE (b * c)) (p : 0 < b) (q : 0 ≤ c) : y.sqTail b ≤ c := by
  refine le_of_mul_le_mul_left ?_ p
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), sqTail, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((y.integrable_sqTail b).const_mul b) (.of_forall fun _ => by positivity)]
  refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) h
  rw [mul_max_of_nonneg _ _ p.le]; exact max_le (by nlinarith [sq_nonneg (x ^ 2 - b), sq_nonneg x]) (by rw [mul_zero]; positivity)

theorem tiny_mix : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → ∀ n ∈ Icc j (2 * j), mixError M S N n ≤ ε j := by
  have l1 : (1 : ℝ) < ℓ := mod_cast hℓ.out.one_lt
  have T := Tiny.rpow_neg l1 (c := 8⁻¹) (by simp)
  have := M.C_pos
  refine ⟨fun j => 2 * (M.C * (2 * (ℓ : ℝ) ^ (-(8⁻¹ * j : ℝ))) ^ (3⁻¹ : ℝ)) * √(j * (2 * j)), by tiny, ?_⟩
  filter_upwards [eventually_bounded L S, eventually_ge_atTop 8] with j h hj N hN n ⟨a, b⟩
  have := (h N hN).1
  rw [mixError, slack, rpow_neg (by positivity), ← rpow_natCast]
  gcongr
  · exact l1.le
  · rw [inv_mul_le_iff₀ (by simp)]; norm_cast; omega
  · omega
  · norm_cast

variable [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D) {ι : ℝ}

variable [PrimeWeights] [GaloisMarks F S.Good] (hι : ι ∈ Ioc 0 (1 / 2))
include hι

theorem thin_flat : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A g, Far j ξ →
    pair (B.gal n g • B.thin F ι t n ξ A) (B.low j n) ≤ ε j := by
  obtain ⟨ε, hε, h⟩ := wideBox_flat R S F hι
  obtain ⟨δ, hδ, k⟩ := tiny_mix M S
  refine ⟨_, hε.add hδ, ?_⟩
  filter_upwards [h, k, eventually_gt_atTop 0] with j h k hj B f n hn t ξ A g far
  exact (pair_le_wide B F ι t ξ A g (hj.trans_le hn.1).ne' hn.1).trans (add_le_add (h _ f n hn t ξ g far) (k _ f n hn))

theorem lower : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A g, Far j ξ →
    d2 (B.gal n g • B.thin F ι t n ξ A + B.low j n) (B.gal j g • B.thin F ι t j ξ A + B.low j n) ≤ ε j := by
  obtain ⟨ε, hε, h⟩ := thin_flat M S F hι
  have T : Tiny fun j => (ℓ ^ j : ℝ)⁻¹ := by simpa using Tiny.rpow_neg (ℓ := ℓ) (mod_cast hℓ.out.one_lt) one_pos
  refine ⟨fun j => √(2 * ε j) + M.C * (ℓ ^ j : ℝ)⁻¹ ^ (3⁻¹ : ℝ), by tiny, ?_⟩
  filter_upwards [h, (eventually_degree_windowLoads hι.1).far, eventually_gt_atTop 0] with j h k hj B f n hn t ξ A g far
  grw [d2_thin_low B F ι t ξ A g hj.ne' hn.1 (k ξ far), h B f n hn t ξ A g far]

end GaussianFoundations.Motives.Boxes
