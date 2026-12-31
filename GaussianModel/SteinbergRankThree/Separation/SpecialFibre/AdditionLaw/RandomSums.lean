import GaussianModel.MaassForms.RichFields.SiteRelations
import Mathlib.Algebra.Order.BigOperators.Expect

noncomputable section
namespace SteinbergRankThree.Separation.Formula
open GaussianFoundations Maass Finset
open scoped BigOperators

variable {L : Lin} [Tensor L] {U : Type} {n m : ℕ} {S : Set Site} {α p : ℝ}

variable (P : U → L.Sub Unit)

def join (s : Fin n → U) : L.Sub Unit := univ.sup fun i => P (s i)

omit [Tensor L] in
@[simp] theorem join_nil (s : Fin 0 → U) : join P s = ⊥ := rfl

omit [Tensor L] in
@[simp] theorem join_cons (u) (s : Fin n → U) : join P (Fin.cons u s) = P u ⊔ join P s := eq_of_forall_ge_iff (by simp [join, Fin.forall_fin_succ])

omit [Tensor L] in
@[simp] theorem join_append (s : Fin n → U) (t : Fin m → U) : join P (Fin.append s t) = join P s ⊔ join P t :=
  eq_of_forall_ge_iff (by simp [join, Fin.forall_fin_add])

variable [Fintype U]

def meanExcess (u : U) (n : ℕ) : ℝ := 𝔼 s : Fin n → U, exc (P u) (join P s)

@[simp] theorem meanExcess_zero (u) : meanExcess P u 0 = rk (P u) := by simp [meanExcess]

variable [Nonempty U]

variable (A : U → L.Sub Unit)

variable {P A}

end SteinbergRankThree.Separation.Formula
