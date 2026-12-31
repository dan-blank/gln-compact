import GaussianModel.TensorProducts.IntersectionNumbers.HeckeRecurrence

noncomputable section
namespace GaussianTensorProducts.Number
open Finset Real MeasureTheory ComplexConjugate

variable {A B ψ : ℝ → ℝ} {α β r x : ℝ} {p q : ℕ}

def Around (r α : ℝ) (A : ℝ → ℝ) : Prop := ∀ σ, A σ ≠ 0 → |σ - α| ≤ r

namespace Around

theorem mul (h : Around r α A) (f : ℝ → ℝ) : Around r α fun σ => f σ * A σ := fun σ n => h σ (right_ne_zero_of_mul n)

theorem shift (h : Around r 0 A) (α) : Around r α fun σ => A (σ - α) := fun _ n => by simpa using h _ n

theorem compact (h : Around r α A) : HasCompactSupport A := .intro (isCompact_closedBall α r) fun σ => not_imp_comm.1 (h σ)

end Around

def overlap (A B : ℝ → ℝ) (x : ℝ) : ℝ := ∫ σ, A σ * B (σ - x)

theorem overlap_eq_zero (a : Around r α A) (b : Around r β B) (h : 2 * r < |α - β - x|) : overlap A B x = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun σ => by_contra fun n => h.not_ge ?_)
  have := abs_le.1 (a _ (left_ne_zero_of_mul n))
  have := abs_le.1 (b _ (right_ne_zero_of_mul n))
  rw [abs_le]; constructor <;> linarith

def crossAt (T : ℕ → ℂ) (p : ℕ) (A B : ℝ → ℝ) : ℂ := ∑' j : ℕ, T j * (log p * exp (-(j * log p) / 2) * overlap A B (j * log p) : ℝ)

theorem crossAt_eq_zero {T} (a : Around r α A) (b : Around r β B) (h : ∀ j : ℕ, 2 * r < |α - β - j * log p|) : crossAt T p A B = 0 := by
  simp [crossAt, overlap_eq_zero a b (h _)]

theorem crossAt_eq {T} (a : Around r α A) (b : Around r β B) (short : 4 * r < log p) {j : ℕ} (h : |α - β - j * log p| ≤ 2 * r) :
    crossAt T p A B = T j * (log p * exp (-(j * log p) / 2) * overlap A B (j * log p) : ℝ) := by
  refine tsum_eq_single j fun k ne => ?_
  rw [overlap_eq_zero a b]; · simp
  have z := log_natCast_nonneg p
  rw [abs_le] at h
  obtain l | l := ne.lt_or_gt
  · have : (k + 1 : ℝ) ≤ j := mod_cast l
    exact lt_abs.2 (.inl (by nlinarith))
  · have : (j + 1 : ℝ) ≤ k := mod_cast l
    exact lt_abs.2 (.inr (by nlinarith))

def terms (s : Finset ℕ) (T : ℕ → ℕ → ℂ) (m : ℕ) : ℂ := if m.minFac ∈ s then T m.minFac (m.factorization m.minFac) * ArithmeticFunction.vonMangoldt m else 0

variable {s : Finset ℕ} {T : ℕ → ℕ → ℂ}

variable {Λ : Type} [Fintype Λ] {l : Λ → ℂ}

def polar (q : ℕ) (l : Λ → ℂ) (A B : ℝ → ℝ) : ℂ :=
  ∑' j : ℤ, (∑ a, l a ^ j) * overlap (fun σ => exp (σ / 2) * A σ) (fun σ => exp (σ / 2) * B σ) (j * log q)

theorem crossAt_eq_polar (a : Around r α A) (b : Around r β B) (short : 2 * r < log q) (le : β ≤ α) :
    crossAt (fun j => ∑ a, l a ^ j) q (fun σ => exp σ * A σ) B = (log q : ℝ) * polar q l A B := by
  rw [polar, ← Nat.cast_injective.tsum_eq, ← tsum_mul_left]
  · refine tsum_congr fun j => ?_
    have : exp (-(j * log q) / 2) * overlap (fun σ => exp σ * A σ) B (j * log q) =
        overlap (fun σ => exp (σ / 2) * A σ) (fun σ => exp (σ / 2) * B σ) (j * log q) := by
      rw [overlap, ← integral_const_mul]
      congr with σ
      have : exp (-(j * log q) / 2) * exp σ = exp (σ / 2) * exp ((σ - j * log q) / 2) := by rw [← exp_add, ← exp_add]; congr 1; ring
      linear_combination A σ * B (σ - j * log q) * this
    rw [mul_assoc, this]; simp only [zpow_natCast, Int.cast_natCast, Complex.ofReal_mul]; ring
  · refine fun j ne => ⟨j.toNat, Int.toNat_of_nonneg (not_lt.1 fun neg => ne ?_)⟩
    have : (j + 1 : ℝ) ≤ 0 := mod_cast neg
    have z := log_natCast_nonneg q
    simp only [overlap_eq_zero (x := j * log q) (a.mul _) (b.mul _) (lt_abs.2 (.inl (by nlinarith))), Complex.ofReal_zero, mul_zero]

end GaussianTensorProducts.Number
