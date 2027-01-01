import GaussianModel.QuaternionForms.Length.Matrix.Module

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw
open scoped Kronecker

variable {E E' K R ι κ μ ι' κ' : Type} [VField E] [VField E'] [OpField K] [NRing R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  {β α : Type*} [MulAction 𝔖 β] {z : β} {s r t : ℝ}
  {a : Matrix ι κ E} {b : Matrix ι' κ' E} {e : E}

@[simp] theorem rks_kronecker_one [DecidableEq μ] : Mx.rks s (a ⊗ₖ (1 : Matrix μ μ E)) = card μ * Mx.rks s a := by simp [kronecker_one]
@[simp] theorem rks_one_kronecker [DecidableEq μ] : Mx.rks s ((1 : Matrix μ μ E) ⊗ₖ a) = card μ * Mx.rks s a := by
  rw [one_kronecker, reindex_apply, rks_submatrix]; simp

@[simp] theorem poleAt_kronecker_one [DecidableEq μ] : Mx.poleAt s (a ⊗ₖ (1 : Matrix μ μ E)) = card μ * Mx.poleAt s a := by simp [kronecker_one]
@[simp] theorem poleAt_one_kronecker [DecidableEq μ] : Mx.poleAt s ((1 : Matrix μ μ E) ⊗ₖ a) = card μ * Mx.poleAt s a := by
  rw [one_kronecker, reindex_apply, poleAt_submatrix]; simp

namespace MatrixLaw
variable [DecidableEq ι] [DecidableEq ι'] {μ' : Type} [Fintype μ'] {d : Matrix ι μ E} {d' : Matrix ι' μ' E}

def Below (a : Matrix ι κ E) (d : Matrix ι μ E) : Prop := ∃ (S T : Matrix ι ι E) (y : Matrix μ κ E), Retract S T ∧ 0 ≤ Mx.v y ∧ a = S * d * y

end MatrixLaw

end QuaternionForms.Mx
