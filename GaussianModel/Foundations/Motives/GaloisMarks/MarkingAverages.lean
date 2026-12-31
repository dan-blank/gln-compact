import GaussianModel.Foundations.Motives.GaloisMarks.Strips
import GaussianModel.Foundations.Motives.GaloisMarks.LipschitzAverages
import GaussianModel.Foundations.Motives.Reductions.Automorphisms

noncomputable section
namespace GaussianFoundations.Motives.Marks
open GaussianFoundations.Flag MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window log_prime_pos prime_pos weight_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] {M N Ω ξ ξ' ℓ P : ℝ}

def Beyond (Ω ξ : ℝ) : Prop := Ω ^ 12 ≤ exp ξ

theorem Beyond.mono (h : Beyond Ω ξ) (l : ξ ≤ ξ') : Beyond Ω ξ' := le_trans h (by gcongr)
theorem Beyond.of_le (h : Beyond Ω ξ) (p : 0 ≤ M) (l : M ≤ Ω) : Beyond M ξ := le_trans (by gcongr) h
theorem Beyond.error (h : Beyond Ω ξ) (p : 0 < Ω) : Ω * exp (-ξ / 4) ≤ (Ω ^ 2)⁻¹ := by
  have : Ω ^ 3 ≤ exp (ξ / 4) := le_of_pow_le_pow_left₀ four_ne_zero (exp_pos _).le (by rw [← pow_mul, ← exp_nat_mul]; exact h.trans_eq (by ring_nf))
  grw [neg_div, exp_neg, ← this]; field_simp; rfl

variable (D G) in
structure Setup extends Strips D G where
  γ : G →* Aut L
  m : L.SubspaceFlag
  b : ℝ
  one_le : 1 ≤ b
  neutral : m.In (Neutral ·)
  markingLawSupportedInIcc : m.LawSupportedIn (Icc (-b) b)
  mean : m.mean = 0
  S : Set Site
  countable : S.Countable
  disjoint : Disjoint C.sites S
  on (g) : (γ g • m).In (On S ·)
  (ι x y : ℝ)
  cut : 0 < x ∧ x ≤ y ∧ y < ι ∧ ι ≤ 1 / 2 ∧ y - x ≤ ι / 2

namespace Setup
variable (A : Setup D G)

theorem ι_pos : 0 < A.ι := by grind [A.cut]
theorem b_pos : 0 < A.b := one_pos.trans_le A.one_le

structure BoundsData (M : ℝ) : Prop where
  big : 10000 ≤ M
  b : 100 * A.b ≤ M * A.ι
  Γ : 100 * A.b * A.Γ ≤ M * A.ι ^ 2
  weighs : Weighs M
  good (p : Nat.Primes) : M < p → p ∈ A.C.good

namespace BoundsData
variable {A} (h : A.BoundsData M)
include h

theorem pos : 0 < M := by linarith [h.big]
theorem one_le : 1 ≤ M := by linarith [h.big]
theorem b_le : 200 * A.b ≤ M := by nlinarith [h.b, A.cut.2.2.2.1, h.pos]

theorem Γ_le : 400 * A.Γ ≤ M := by
  have := h.Γ; have n := A.Γ_nonneg; have p := h.pos; have i := A.ι_pos
  grw [← A.one_le, A.cut.2.2.2.1] at this; linarith

theorem mono (l : M ≤ N) : A.BoundsData N :=
  ⟨h.big.trans l, h.b.trans (by have := A.ι_pos; gcongr), h.Γ.trans (by gcongr), h.weighs.mono l, fun p k => h.good p (l.trans_lt k)⟩

theorem le_pow (n : ℕ) (k : n ≠ 0 := by norm_num) : M ≤ M ^ n := le_self_pow₀ h.one_le k
theorem pow_le (m n : ℕ) (k : m ≤ n := by norm_num) : M ^ m ≤ M ^ n := pow_le_pow_right₀ h.one_le k
theorem pow (n : ℕ) (k : n ≠ 0 := by norm_num) : A.BoundsData (M ^ n) := h.mono (h.le_pow n k)

theorem gap (m n : ℕ) (k : m < n := by norm_num) : 10000 * M ^ m ≤ M ^ n := by have := h.pos; grw [h.big, ← pow_succ', h.pow_le _ _ k]

theorem inv_gap (m n : ℕ) (k : m < n := by norm_num) : 10000 * (M ^ n)⁻¹ ≤ (M ^ m)⁻¹ := by
  have := h.pos; field_simp; exact h.gap m n k

theorem lt_exp (f : Beyond M ξ) : M < exp ξ := (lt_self_pow₀ (by linarith [h.big]) (by norm_num)).trans_le f
theorem far_pos (f : Beyond M ξ) : 0 < ξ := one_lt_exp_iff.1 (h.one_le.trans_lt (h.lt_exp f))

theorem far_good (f : Beyond M ξ) {p : Nat.Primes} (l : ξ ≤ log p) : p ∈ A.C.good :=
  h.good p ((h.lt_exp f).trans_le ((le_log_iff_exp_le (prime_pos p)).1 l))

theorem weight (f : Beyond M ξ) (n : 0 ≤ ℓ) (l : ξ ≤ P) : ℓ - (M ^ 2)⁻¹ ≤ (weights ℓ P).degree ∧ (weights ℓ P).degree ≤ ℓ + (M ^ 2)⁻¹ := by
  have := abs_le.1 ((h.weighs n l).trans (f.error h.pos)); constructor <;> linarith

end BoundsData

def load (ξ : ℝ) : Nat.Primes →₀ ℝ := A.ι⁻¹ • (weights A.x ξ + weights (A.ι - A.y) (ξ + A.y))

def len : ℝ := A.x + (A.ι - A.y)

theorem len_mem : A.ι / 2 ≤ A.len ∧ A.len ≤ A.ι := by grind [A.cut, len]

theorem load_apply (ξ p) : A.load ξ p =
    if ξ ≤ log p ∧ log p < ξ + A.x ∨ ξ + A.y ≤ log p ∧ log p < ξ + A.ι then A.ι⁻¹ * (log p / p) else 0 := by
  have := A.cut
  simp only [load, Finsupp.smul_apply, Finsupp.add_apply, weights_apply, smul_eq_mul]; split_ifs <;> grind

theorem load_nonneg (ξ p) : 0 ≤ A.load ξ p := by have := weight_pos p; have := A.ι_pos; rw [load_apply]; positivity

theorem mem_of_load {p} (h : A.load ξ p ≠ 0) : ξ ≤ log p ∧ log p < ξ + 1 / 2 := by have := A.cut; rw [load_apply] at h; grind

def mark (ω : PrimePlace L) : L.SubspaceFlag := (A.γ (A.F ω))⁻¹ • A.m

theorem avg (ξ) : Avg D (A.load ξ) (exp (ξ - A.t)) A.mark := ⟨A.load_nonneg ξ, exp_pos _, A.marks.map fun g => (A.γ g)⁻¹ • A.m⟩

def Y (ξ : ℝ) (g : G) : L.SubspaceFlag := A.γ g • average D (A.load ξ) (exp (ξ - A.t)) A.mark

theorem smul_Y (ξ g f) : A.γ g • A.Y ξ f = A.Y ξ (g * f) := by simp [Y, mul_smul]
theorem smul_step (ξ g f τ) : A.γ g • A.Y ξ f τ = A.Y ξ (g * f) τ := by rw [← smul_Y]; rfl
theorem rk_Y (ξ g τ) : rk (A.Y ξ g τ) = rk (A.Y ξ 1 τ) := by simp [Y]

variable {A} in
theorem BoundsData.degree (h : A.BoundsData M) (f : Beyond M ξ) : |A.ι * (A.load ξ).degree - A.len| ≤ 2 * (M ^ 2)⁻¹ := by
  obtain ⟨a, b, c, -⟩ := A.cut
  have := h.weight f a.le le_rfl; have := h.weight f (sub_nonneg.2 c.le) (P := ξ + A.y) (by linarith)
  rw [load, degree_smul, map_add, mul_inv_cancel_left₀ A.ι_pos.ne', len, abs_le]; constructor <;> linarith

variable {A} in
theorem BoundsData.degree_le (h : A.BoundsData M) (f : Beyond M ξ) : (A.load ξ).degree ≤ 2 := by
  have : (M ^ 1)⁻¹ ≤ A.ι := by rw [pow_one, inv_le_iff_one_le_mul₀' h.pos]; linarith [h.b, A.one_le]
  nlinarith [(abs_le.1 (h.degree f)).2, A.ι_pos, A.len_mem, h.inv_gap 1 2]

variable [Averages L]

@[simp] theorem mean_Y (ξ g) : (A.Y ξ g).mean = 0 := by simp [Y, mean_average (A.avg ξ), mark, A.mean]
theorem Y_eq (ξ g) : average D (A.load ξ) (exp (ξ - A.t)) (fun ω => A.γ (g * (A.F ω)⁻¹) • A.m) = A.Y ξ g := by
  simp [Y, ← average_aut (A.avg ξ), mark, mul_smul]

theorem on_Y (ξ g τ) : On A.S (A.Y ξ g τ) :=
  A.Y_eq ξ g ▸ on_average ((A.avg ξ).of_marks (A.marks.map fun f => A.γ (g * f⁻¹) • A.m)) (fun _ => A.on _) τ

namespace BoundsData
variable {A} (h : A.BoundsData M) (f : Beyond M ξ)
include h f

theorem markingAverage_lawSupportedIn (g) : (A.Y ξ g).LawSupportedIn (Icc (-(2 * A.b)) (2 * A.b)) := by
  have := mul_le_mul_of_nonneg_right (h.degree_le f) A.b_pos.le
  exact (Aut.lawSupportedIn_smul_iff ..).2 <| ((A.avg ξ).average_lawSupportedIn (.of_forall fun _ => (Aut.lawSupportedIn_smul_iff ..).2 A.markingLawSupportedInIcc)).mono
    (Icc_subset_Icc (by linarith) this)

omit h f [Averages L] [Sheaves L] [Places L] in
theorem _root_.GaussianFoundations.Motives.Marks.norm_le {y : L.SubspaceFlag} {b : ℝ} (h : y.LawSupportedIn (Icc (-b) b)) (p : 0 ≤ b) : ‖y‖ ≤ b :=
  sqrt_le_iff.2 ⟨p, (integral_mono_ae y.integrable_sq (integrable_const (b ^ 2)) (Eventually.mono h fun _ h => sq_le_sq' h.1 h.2)).trans (by simp)⟩

end BoundsData
end Setup
end GaussianFoundations.Motives.Marks
