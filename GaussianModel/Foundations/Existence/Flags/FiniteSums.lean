import GaussianModel.Foundations.Existence.Flags.Basic
import GaussianModel.Foundations.Sites.SortedChain

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
open Nullstellensatz (inf_le_times times_mono map_times)
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  [CompleteSpace α] [CompleteSpace β] {I : Type*} {s : Finset I} {y z : I → Flag α} {a b c : I → ℝ} {P : α → Prop}

macro "by_terms " s:term : tactic => `(tactic| (
  simp only [fsum, fprod, ← Finset.sum_map_toList, ← Finset.prod_map_toList]
  induction Finset.toList $s <;> simp only [List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, List.prod_nil, List.prod_cons, List.foldr_nil, List.foldr_cons]))

@[simp] theorem flagSum_empty (y : I → Flag α) : fsum ∅ y = 0 := by simp [fsum]
@[simp] theorem flagSum_singleton (y : I → Flag α) (i) : fsum {i} y = y i := by simp [fsum]
@[simp] theorem mean_flagSum (s) (y : I → Flag α) : (fsum s y).mean = ∑ i ∈ s, (y i).mean := by by_terms s <;> simp [*]

theorem add_ind_apply (y : Flag α) (A : α) (t : ℝ) : (y + ind A) t = y t ⊔ y (t - 1) ⊓ A := by
  have := RankLattice.isModular (α := α)
  refine le_antisymm ?_ (sup_le (by simpa [ind_apply] using inf_le_add y (ind A) (add_zero t).ge) (by simpa [ind_apply, one_pos.not_ge] using inf_le_add y (ind A) (sub_add_cancel t 1).ge))
  refine ge_of_tendsto ((y.tendsto_lt t).sup_nhds (Tendsto.inf_nhds (f := fun s => y (s - 1)) (by simpa only [← shift_apply] using (y.shift 1).tendsto_lt t) tendsto_const_nhds))
    (eventually_nhdsWithin_of_forall fun s (l : s < t) => ?_)
  show _ ≤ y s ⊔ y (s - 1) ⊓ A
  rw [inf_comm, ← sup_inf_assoc_of_le _ (y.antitone (by simp))]
  refine le_inf ((add_le_sup _ _ (add_sub_cancel s t).le).trans (sup_le_sup_left ?_ _)) ((add_le_sup _ _ (add_sub_cancel (s - 1) t).le).trans (sup_le le_rfl ?_)) <;>
    rw [ind_apply] <;> split_ifs <;> first | (exfalso; linarith) | simp

omit [CompleteSpace α] in
@[simp] theorem flagProd_empty (y : I → Flag α) : fprod ∅ y = const 1 := by simp [fprod]

variable (h : ∀ i, IsWeight (y i))
include h

end GaussianFoundations.Existence.Flags
