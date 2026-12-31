import Mathlib

noncomputable section
namespace QuaternionForms.Text.Examples
open Matrix Function
open scoped Kronecker

variable {K n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

def inflate [CommRing K] (e : m ≃ n × k) : Matrix n n K →+* Matrix m m K where
  toFun a := (a ⊗ₖ (1 : Matrix k k K)).submatrix e e
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by simp [add_kronecker, submatrix_add]
  map_mul' _ _ := by simp [← mul_kronecker_mul]

theorem inflate_apply [CommRing K] (e : m ≃ n × k) (a : Matrix n n K) (i j) :
    inflate e a i j = if (e i).2 = (e j).2 then a (e i).1 (e j).1 else 0 := by simp [inflate, one_apply]

class MatNorm (K : Type) [NormedField K] where
  err : ℝ
  Le {n : Type} [Fintype n] [DecidableEq n] : ℝ → Matrix n n K → Prop
  mono {n : Type} [Fintype n] [DecidableEq n] {s t} {a : Matrix n n K} : Le s a → t ≤ s → Le t a
  add {n : Type} [Fintype n] [DecidableEq n] {s} {a b : Matrix n n K} : Le s a → Le s b → Le (s - err) (a + b)
  mul {n : Type} [Fintype n] [DecidableEq n] {s t} {a b : Matrix n n K} : Le s a → Le t b → Le (s + t) (a * b)
  diagonal {n : Type} [Fintype n] [DecidableEq n] {s} {d : n → K} : (∀ j, ‖d j‖ ≤ Real.exp (-s)) → Le s (diagonal d)
  entry {n : Type} [Fintype n] [DecidableEq n] {s} {a : Matrix n n K} : Le s a → ∀ i j, ‖a i j‖ ≤ Real.exp (-s)
  perm {n : Type} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) : Le 0 (σ.permMatrix K)
  inflate {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] (e : m ≃ n × k) {s}
    {a : Matrix n n K} : Le s a → Le s (inflate e a)
  smith {n : Type} [Fintype n] [DecidableEq n] (a : Matrix n n K) : ∃ (g h : (Matrix n n K)ˣ) (d : n → K),
    (Le 0 g.1 ∧ Le 0 (g⁻¹).1) ∧ (Le 0 h.1 ∧ Le 0 (h⁻¹).1) ∧ g * a * h = .diagonal d

variable [NormedField K] [MatNorm K] {s : ℝ} {a : Matrix n n K}

end QuaternionForms.Text.Examples
