import GaussianModel.Foundations.Motives.GaloisMarks.Defs
import GaussianModel.Foundations.Motives.Averages.Basic

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Filter Real
open Integers (PrimePlace placesOver window primesIn weight_pos)
variable {ι ℓ ℓ' P ξ ξ' M : ℝ} {p : Nat.Primes}

namespace Marks

def weights (ℓ P : ℝ) : Nat.Primes →₀ ℝ := .indicator (primesIn ℓ P) fun p _ => log p / p

theorem weights_apply : weights ℓ P p = if P ≤ log p ∧ log p < P + ℓ then log p / p else 0 := by classical simp [weights, Finsupp.indicator_apply]
theorem weights_nonneg (ℓ P p) : 0 ≤ weights ℓ P p := by rw [weights_apply]; split_ifs; exacts [(weight_pos p).le, le_rfl]
theorem support_weights : (weights ℓ P).support = primesIn ℓ P := by ext p; simp [weights_apply, (weight_pos p).ne']
theorem weights_of_mem (h : p ∈ primesIn ℓ P) : weights ℓ P p = log p / p := Finsupp.indicator_of_mem h _

theorem degree_weights : (weights ℓ P).degree = ∑ p ∈ primesIn ℓ P, log p / p :=
  Finset.sum_congr support_weights fun _ => weights_of_mem

theorem degree_eq {u : Nat.Primes →₀ ℝ} {S} (h : u.support ⊆ S) : u.degree = ∑ p ∈ S, u p := Finset.sum_subset h (by simp)
theorem degree_nonneg {u : Nat.Primes →₀ ℝ} (h : ∀ p, 0 ≤ u p) : 0 ≤ u.degree := Finset.sum_nonneg fun p _ => h p

@[simp] theorem degree_smul (c : ℝ) (u : Nat.Primes →₀ ℝ) : (c • u).degree = c * u.degree := by
  rw [degree_eq Finsupp.support_smul, degree_eq le_rfl, Finset.mul_sum]; rfl

def Weighs (M : ℝ) : Prop := ∀ ⦃ℓ P ξ⦄, 0 ≤ ℓ → ξ ≤ P → |(weights ℓ P).degree - ℓ| ≤ M * exp (-ξ / 4)

theorem Weighs.mono {N} (h : Weighs M) (l : M ≤ N) : Weighs N := fun _ _ _ a b => (h a b).trans (by gcongr)

theorem exists_weighs [PrimeWeights] : ∃ M > 0, Weighs M :=
  PrimeWeights.sum_primesIn.imp fun _ ⟨c, h⟩ => ⟨c, fun ℓ P _ a b => degree_weights ▸ (h ℓ a P).trans (by gcongr)⟩

end Marks
open Marks

theorem windowLoads_eq : windowLoads ι ξ = (weights ι ξ).degree⁻¹ • weights ι ξ := by
  classical
  ext p; rw [degree_weights]; simp [windowLoads, weights, Finsupp.indicator_apply, div_eq_inv_mul _ (Finset.sum ..)]

theorem windowLoads_nonneg (ι ξ p) : 0 ≤ windowLoads ι ξ p := by
  rw [windowLoads_eq]; exact mul_nonneg (inv_nonneg.2 (degree_nonneg (weights_nonneg _ _))) (weights_nonneg ..)

theorem support_windowLoads : (windowLoads ι ξ).support = primesIn ι ξ :=
  (Finsupp.support_indicator_subset ..).antisymm fun p h => by
    rw [Finsupp.mem_support_iff, Finsupp.indicator_of_mem h]
    exact (div_pos (weight_pos p) (Finset.sum_pos (fun q _ => weight_pos q) ⟨p, h⟩)).ne'

theorem degree_windowLoads_le (ι ξ) : (windowLoads ι ξ).degree ≤ 1 := by rw [windowLoads_eq, degree_smul]; exact inv_mul_le_one

theorem degree_windowLoads (h : (primesIn ι ξ).Nonempty) : (windowLoads ι ξ).degree = 1 := by
  rw [windowLoads_eq, degree_smul, degree_weights]; exact inv_mul_cancel₀ (Finset.sum_pos (fun q _ => weight_pos q) h).ne'

theorem eventually_degree_windowLoads [PrimeWeights] (h : 0 < ι) : ∀ᶠ ξ in atTop, (windowLoads ι ξ).degree = 1 :=
  ((PrimeWeights.tendsto_sum h.le).eventually_ne h.ne').mono fun _ n => degree_windowLoads (Finset.nonempty_of_sum_ne_zero n)

theorem _root_.Filter.Eventually.far {Q : ℝ → Prop} (h : ∀ᶠ ξ in atTop, Q ξ) : ∀ᶠ j in atTop, ∀ ξ, Far j ξ → Q ξ :=
  ((tendsto_pow_atTop four_ne_zero).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_forall_ge_atTop.2 h)

theorem Marks.Weighs.near (h : Weighs M) (i : 0 < ι) (l : ξ ≤ ξ') : ∃ u : Nat.Primes →₀ ℝ,
    u.degree ≤ M * exp (-ξ / 4) / ι ∧ ∀ p, |windowLoads ι ξ' p - ι⁻¹ * weights ι ξ' p| ≤ u p := by
  refine ⟨|(weights ι ξ').degree⁻¹ - ι⁻¹| • weights ι ξ', ?_, fun p => by simp [windowLoads_eq, ← sub_mul, abs_of_nonneg (weights_nonneg ..)]⟩
  grw [← h i.le l, degree_smul]
  obtain e | e := (degree_nonneg (weights_nonneg ι ξ')).eq_or_lt
  · rw [← e, mul_zero]; positivity
  · rw [inv_sub_inv e.ne' i.ne', abs_div, abs_of_pos (mul_pos e i), abs_sub_comm]; field_simp; rfl

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {m : PrimePlace L → L.SubspaceFlag} {u w w' : Nat.Primes →₀ ℝ} {s s' b : ℝ}

theorem avg_windowLoads (h : IsMarks D m) (ι ξ x) : Avg D (windowLoads ι ξ) (exp x) m := ⟨windowLoads_nonneg _ _, exp_pos _, h⟩

variable [Averages L]

theorem Avg.d2_loads (h : Avg D w s m) (k : Avg D w' s' m) (p : 0 ≤ b) (n : ∀ ω, ‖m ω‖ ≤ b) (l : ∀ p, |w p - w' p| ≤ u p) :
    d2 (average D w s m) (average D w' s' m) ≤ (u.degree + 2 * (|s - s'| / s) * w'.degree) * b := by
  classical
  set S := w.support ∪ w'.support ∪ u.support
  have sub : w.support ⊆ S ∧ w'.support ⊆ S ∧ u.support ⊆ S := by grind
  have hs := h.pos
  have a := (h.d2_smul_le_sum k sub.1 sub.2.1).trans <| Finset.sum_le_sum (g := fun p => (s * u p + |s - s'| * w' p) * b) fun q _ => by
    refine (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) (integrable_const ((s * u q + |s - s'| * w' q) * b))
      (.of_forall fun v => ?_)).trans (by simp)
    dsimp only
    grw [d2_smul_smul _ (mul_nonneg hs.le (h.nonneg q)) (mul_nonneg k.pos.le (k.nonneg q)), n, abs_sub_le _ (s * w' q), ← mul_sub, ← sub_mul,
      abs_mul, abs_mul, l, abs_of_pos hs, abs_of_nonneg (k.nonneg q)]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← degree_eq sub.2.2, ← degree_eq sub.2.1] at a
  refine le_of_mul_le_mul_left ?_ hs
  grw [← d2_smul _ _ hs.le, d2_triangle _ (s' • average D w' s' m), a, d2_smul_smul _ k.pos.le hs.le, k.norm_le,
    k.integral_le (fun ω => (m ω).norm_nonneg) (.of_forall n), abs_sub_comm s']
  apply le_of_eq; field_simp; ring

end GaussianFoundations.Motives
