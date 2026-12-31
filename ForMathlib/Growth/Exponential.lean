import ForMathlib.Growth.Scale
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

namespace GrowthScale

def exponential (σ : GrowthScale) : GrowthScale where
  dim := σ.dim
  size s := 2 ^ σ s
  two_le_dim := σ.two_le_dim
  dim_le_size s := le_two_pow_of_le (σ.dim_le_size s)
  two_mul_dim_le := σ.two_mul_dim_le
  size_pow_dim_le s := pow_le_two_pow le_rfl (σ.dim_le_size s)

variable (σ : GrowthScale) (s : ℕ)

@[simp] theorem dim_exponential : σ.exponential.dim s = σ.dim s := rfl

@[simp] theorem size_exponential : σ.exponential s = 2 ^ σ s := rfl

def pow (X : ℕ) : GrowthScale where
  dim := σ.size
  size s := (X + 2) ^ σ s
  two_le_dim := σ.two_le
  dim_le_size _ := (Nat.lt_pow_self (by omega)).le
  two_mul_dim_le s := mul_le (σ.two_le s) le_rfl
  size_pow_dim_le s := (pow_mul ..).ge.trans (Nat.pow_le_pow_right (by omega) (σ.mul_self_le s))

def comp {f : ℕ → ℕ} (hf : StrictMono f) : GrowthScale where
  dim := σ.dim ∘ f
  size := σ.size ∘ f
  two_le_dim _ := σ.two_le_dim _
  dim_le_size _ := σ.dim_le_size _
  two_mul_dim_le s := (σ.two_mul_dim_le _).trans (σ.dim_mono (hf s.lt_succ_self))
  size_pow_dim_le s := (σ.size_pow_dim_le _).trans (σ.mono (hf s.lt_succ_self))

def exp : GrowthScale := σ.pow 0

@[simp] theorem dim_exp : σ.exp.dim s = σ s := rfl

@[simp] theorem size_exp : σ.exp s = 2 ^ σ s := rfl

end GrowthScale
