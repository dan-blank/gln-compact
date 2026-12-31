module

public import AbcConjecture.Foundations.JetTheory.Lifts.Variables
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations.Rounding
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ}

private theorem eventually_mul_tinyError_succ_le (k : ℝ) (c : ℕ) :
    ∀ᶠ s : Sc in adm, 0 < s.ti (c + 1) ∧ k * s.ti (c + 1) ≤ s.ti c ∧ s.ti c ≤ 1 := by
  filter_upwards [eventually_mul_pow_mul_tinyError_le k 0 c, eventually_error_pos_antitone] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.ti] using anti (Nat.zero_le c)⟩
private theorem ev_most {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ) : ∀ᶠ s : Sc in adm, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    Most (s.ti c) fun p : PrimeWindow₂ C₀ s.J => s.lam ^ b * f p.1 ≤ s.ti c ^ 2 := by
  filter_upwards [eventually_pow_nine_le_primeCount h₀, ev_J 1 c, ev_J 1 (b + 2 * c), ev_J_ge 2, ev_lam_ge 1] with s nP hc hb hJ hl f h0 sum
  rw [one_mul] at hc hb
  have hJ0 : 0 < s.J := by linarith
  have ti : s.ti c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (Most.of_log_sum f h0 (inv_pos.2 hJ0) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.ti c * s.J⁻¹ * JetTheory.nP C₀ s.J := by rw [ti]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.ti c ^ 2 := by rw [ti]; field

variable (hA : HeightLaws d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
include h₀
private theorem ev_pair (c : ℕ) : ∀ᶠ s : Sc in adm, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.ti (c + 1) ∧ dist z' z ≤ 2 * s.ti (c + 1) ∧ A.Fin' (y' ⊞₂ z') ∧
      InRange (y' ⊞₂ z') (R + R' + 4 * s.ti (c + 1)) ∧ d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      Most (s.ti (c + 1)) fun p : PrimeWindow₂ C₀ s.J =>
        dist (A.reduceFiltration p.1 (y' ⊞₂ z')) (A.reduceFiltration p.1 y' ⊞₂ A.reduceFiltration p.1 z') ≤ s.ti (c + 1) ∧
        dist y' z' ≤ dist (A.reduceFiltration p.1 y') (A.reduceFiltration p.1 z') + s.ti (c + 1) := by
  filter_upwards [ev_most h₀ (c + 1) (c + 1), eventually_mul_tinyError_succ_le 2 c, ev_lam_ge 16, ev_lam_ge (8 * C), ev_J 1 (3 * c + 2),
    ev_J_ge 3] with s most ⟨δ₀, δ₁, δ₂⟩ hl hC hlJ hJ y z R R' B B' hy hz hR hR' hB hB'
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    round_pair (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have margin : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.ti (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.ti, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact hJ.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (most f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.ti (c + 1) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.reduceFiltration p.1 y') (y := A.reduceFiltration p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
theorem op_box (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.ti c ∧
      Most (s.ti c) fun p : PrimeWindow₂ C₀ s.J => dist (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 y ⊞₂ A.reduceFiltration p.1 z) ≤ s.ti c := by
  refine ⟨3 * c + 2, ?_⟩
  filter_upwards [ev_pair hA h₀ c, eventually_mul_tinyError_succ_le 9 c] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  obtain ⟨y', z', ny, nz, fin, range, height, most⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have near := dist_box y' z' y z
  obtain ⟨ctr, mean⟩ := dist_centered_le (mass_arith A) (y' ⊞₂ z') (x := y ⊞₂ z)
    (by rw [Fil.mean_box, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.ctr hA fin range).mono (by linarith) height, by linarith,
    most.mono (by linarith) fun p hp => ?_⟩
  have shift := lipschitz_dist_reduction_le p.1 (y' ⊞₂ z').ctr (y' ⊞₂ z')
  rw [Fil.ctr, Fil.dist_addConst_self (mass_arith A), abs_neg, ← Fil.ctr] at shift
  linarith [hp.1, lipschitz_dist_reduction_le p.1 y' y, lipschitz_dist_reduction_le p.1 z' z,
    dist_box (A.reduceFiltration p.1 y') (A.reduceFiltration p.1 z') (A.reduceFiltration p.1 y) (A.reduceFiltration p.1 z),
    dist_triangle4 (A.reduceFiltration p.1 (y' ⊞₂ z').ctr) (A.reduceFiltration p.1 (y' ⊞₂ z')) (A.reduceFiltration p.1 y' ⊞₂ A.reduceFiltration p.1 z')
      (A.reduceFiltration p.1 y ⊞₂ A.reduceFiltration p.1 z)]
private theorem op_boxSum (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (boxSum u N) ≤ N * s.ti (2 * c + 1) ∧
      Most (N * s.ti (2 * c + 1)) fun p : PrimeWindow₂ C₀ s.J =>
        dist (A.reduceFiltration p.1 w) (boxSum (fun i => A.reduceFiltration p.1 (u i)) N) ≤ N * s.ti (2 * c + 1) := by
  obtain ⟨C', box⟩ := op_box hA h₀ (2 * c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [box, ev_lam_ge 2, ev_J 3 c, ev_J 1 C', ev_J_ge 2] with s box hl hc hC hJ u N R B hu hN hR hB
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.zero hA, by simp [boxSum], .of_forall (by simp) fun p => ?_⟩
    simpa [boxSum] using nrm_eq_zero.1 ((mean_reduction_and_norm_reduction (A := A) p.1 0).2.trans nrm_zero)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, near, most⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', rat', near', most'⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [boxSum, Nat.cast_succ]
    refine ⟨w', rat'.mono (by linarith) (by linarith), ?_, (most.and most').mono (by linarith) fun p hp => ?_⟩
    · have := dist_box w (u N) (boxSum u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (w ⊞₂ u N) (boxSum u N ⊞₂ u N)]
    · have := dist_box (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 (u N)) (boxSum (fun i => A.reduceFiltration p.1 (u i)) N) (A.reduceFiltration p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.reduceFiltration p.1 w') (A.reduceFiltration p.1 w ⊞₂ A.reduceFiltration p.1 (u N))
        (boxSum (fun i => A.reduceFiltration p.1 (u i)) N ⊞₂ A.reduceFiltration p.1 (u N))]
theorem exists_isRat_near_boxMean (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (sN u N) ≤ s.ti c ∧
      Most (s.ti c) fun p : PrimeWindow₂ C₀ s.J => dist (A.reduceFiltration p.1 w) (sN (fun i => A.reduceFiltration p.1 (u i)) N) ≤ s.ti c := by
  obtain ⟨C', sums⟩ := op_boxSum hA h₀ c
  refine ⟨C', ?_⟩
  filter_upwards [sums, eventually_mul_pow_mul_tinyError_le 1 c c, eventually_error_pos_antitone] with s sums small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  obtain ⟨w, rat, near, most⟩ := sums u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.ti (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.ti c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹,
    (HCone.dist_smul _ _ _).trans_le (mean _ near), most.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [Arith.reduceFil_smul]
    exact (HCone.dist_smul _ _ _).trans_le (mean _ hp)
end AbcFoundations.JetTheory
