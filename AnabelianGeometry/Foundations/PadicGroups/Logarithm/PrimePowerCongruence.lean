import AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.LogarithmLatticeDefs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PadicDivisibilityPowers

variable {p : ℕ} [hp : Fact p.Prime]

variable {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]

theorem pDiv_zero (k : ℕ) : IsDivisibleByPrimePow p k (0 : AA) := ⟨0, by simp⟩

theorem pDiv_pow_smul_self (k : ℕ) (y : AA) : IsDivisibleByPrimePow p k (((p : ℤ_[p]) ^ k) • y) := ⟨y, rfl⟩

theorem pDiv_add {k : ℕ} {Y Z : AA} (h1 : IsDivisibleByPrimePow p k Y) (h2 : IsDivisibleByPrimePow p k Z) : IsDivisibleByPrimePow p k (Y + Z) := by
  obtain ⟨y, rfl⟩ := h1; obtain ⟨z, rfl⟩ := h2; exact ⟨y + z, by rw [smul_add]⟩

theorem pDiv_neg {k : ℕ} {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p k (-Y) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨-y, by rw [smul_neg]⟩

theorem pDiv_sub {k : ℕ} {Y Z : AA} (h1 : IsDivisibleByPrimePow p k Y) (h2 : IsDivisibleByPrimePow p k Z) : IsDivisibleByPrimePow p k (Y - Z) := by
  rw [sub_eq_add_neg]; exact pDiv_add h1 (pDiv_neg h2)

theorem pDiv_mul_left {k : ℕ} (x : AA) {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p k (x * Y) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨x * y, by rw [mul_smul_comm]⟩

theorem pDiv_mul_right {k : ℕ} {Y : AA} (h : IsDivisibleByPrimePow p k Y) (x : AA) : IsDivisibleByPrimePow p k (Y * x) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨y * x, by rw [smul_mul_assoc]⟩

theorem pDiv_smul {k : ℕ} (a : ℤ_[p]) {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p k (a • Y) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨a • y, by rw [smul_comm]⟩

theorem pDiv_of_le {j k : ℕ} (hjk : j ≤ k) {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p j Y := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨((p : ℤ_[p]) ^ (k - j)) • y, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hjk]

theorem pDiv_add_pow_smul (a : ℕ) {k : ℕ} {Y : AA} (h : IsDivisibleByPrimePow p k Y) :
    IsDivisibleByPrimePow p (a + k) (((p : ℤ_[p]) ^ a) • Y) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨y, by rw [smul_smul, ← pow_add]⟩

theorem pDiv_mul {a b : ℕ} {Y Z : AA} (h1 : IsDivisibleByPrimePow p a Y) (h2 : IsDivisibleByPrimePow p b Z) : IsDivisibleByPrimePow p (a + b) (Y * Z) := by
  obtain ⟨y, rfl⟩ := h1; obtain ⟨z, rfl⟩ := h2
  exact ⟨y * z, by rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]⟩

theorem smul_cast (n : ℕ) (W : AA) : (n : ℤ_[p]) • W = (n : AA) * W := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

theorem pow_sq_form (W : AA) (n : ℕ) : ∃ Q : AA, (1 + W) ^ n - 1 - (n : AA) * W = W * W * Q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨Q * (1 + W) + (n : AA), ?_⟩
    have e1 : (1 + W) ^ n = W * W * Q + 1 + (n : AA) * W := by rw [← hQ]; abel
    have e2 : (n : AA) * W * W = W * W * (n : AA) := by
      rw [mul_assoc, (Nat.cast_commute n (W * W)).eq]
    rw [pow_succ, e1]; push_cast
    calc (W * W * Q + 1 + (n : AA) * W) * (1 + W) - 1 - ((n : AA) + 1) * W
        = W * W * (Q * (1 + W)) + (n : AA) * W * W := by noncomm_ring
      _ = _ := by rw [e2]; noncomm_ring

end PadicDivisibilityPowers
end Hzk
end G
end PadicSections
