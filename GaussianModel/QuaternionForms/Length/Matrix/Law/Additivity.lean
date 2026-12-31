import GaussianModel.QuaternionForms.Length.Matrix.Law.PoleLength

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw

variable {A E E' ι κ μ ι' κ' σ : Type} [Ring A] [VField E] [VField E'] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype σ]
  {β α : Type*} [MulAction 𝔖 β] {z : β} {a a' : Matrix ι κ E} {b : Matrix κ μ E} {q : Matrix κ ι E} {c e : E} {s s' r r' ε : ℝ} {t : EReal}

section
variable {a a' : Matrix κ κ E}

section
variable [DecidableEq κ]

@[simp] theorem len_one : Mx.len (1 : Matrix κ κ E) = 0 := by simp [len_eq_zero_iff, rks_one]

theorem Within.rks_mul_left (h : Mx.Within r r a) (s : ℝ) (b : Matrix κ μ E) : Mx.rks s (a * b) = Mx.rks (s - r) b :=
  (rks_mul_le_of_left h.le ..).antisymm (by simpa [← Matrix.mul_assoc, Ring.inverse_mul_cancel _ h.unit] using rks_mul_le_of_left h.inv (s - r) (a * b))

end

end

end QuaternionForms.Mx
