import GaussianModel.MaassForms.HardSubspace.Permutations.Tables

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Finset Equiv
open scoped BigOperators
variable {K : Lin} [Tensor K] {α I : Type*} [Fintype α] [DecidableEq I] {Q : Partition K α} {T : ℕ}

def completed (S : Finset I) (π : Perm I) : Perm (I ⊕ I) := Function.Involutive.toPerm
  (Sum.elim (fun i => if i ∈ S then .inr (π i) else .inl i) fun j => if π.symm j ∈ S then .inl (π.symm j) else .inr j)
  (by rintro (i | j) <;> dsimp <;> split_ifs <;> simp [*])

theorem completed_inl {S : Finset I} {π i} : completed S π (.inl i) = if i ∈ S then .inr (π i) else .inl i := rfl
theorem completed_inr {S : Finset I} {π : Perm I} {j} : completed S π (.inr j) = if π.symm j ∈ S then .inl (π.symm j) else .inr j := rfl

theorem Stack.lowers_completed (s : Stack Q T) {S : Finset I} {π : α → Perm I} (h : ∀ i ∈ S, ∀ A, s.Lowers ((π · i) ⁻¹' A)) (x z) :
    s.Lowers {a | completed S (π a) x = z} := by
  classical
  have one t : 1 ∈ into (s.F (t + 1)) (s.F t) := le_iff_elements_le.1 (s.anti t)
  have const (p : Prop) : s.Lowers {_a | p} := fun t => by
    by_cases h : p
    · convert one t; exact op_ext Q fun a v m => by simp [proj_apply Q m, h]
    · convert (into _ _).zero_mem; exact op_ext Q fun a v m => by simp [proj_apply Q m, h]
  have l i z : s.Lowers {a | completed S (π a) (.inl i) = z} := by
    simp only [completed_inl]; split_ifs with m; exacts [h i m {j | .inr j = z}, const _]
  obtain i | j := x; · exact l i z
  obtain i | k := z; · convert l i (.inr j) using 3; rw [← eq_symm_apply]; exact eq_comm
  obtain rfl | n := eq_or_ne j k
  swap; · convert const False; rw [completed_inr]; split_ifs <;> simp [n]
  intro t; convert sub_mem (one t) (sum_mem fun i m => h i m {j} t)
  exact op_ext Q fun a v m => by by_cases n : (π a).symm j ∈ S <;> simp only [Op.sub_apply, Op.sum_apply, proj_apply Q m, completed_inr] <;>
    simp [← eq_symm_apply, n]

end Maass.HardSubspace₂.Permutations
