import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.Defs

noncomputable section

namespace SteinbergRankThree.Lam.Rooted

open GaussianFoundations Maass Half MeasureTheory Function Finset
open scoped Pointwise

variable {ι : Type} (F : Rooted ι) {b : ι}

theorem up_ne (n : b ≠ F.root) : F.up b ≠ b := fun e => (F.depth_lt n).ne (congrArg _ e)

@[elab_as_elim] theorem induction {Q : ι → Prop} (b) (root : Q F.root) (step : ∀ b ≠ F.root, Q (F.up b) → Q b) : Q b :=
  (measure F.depth).wf.induction b fun b h => (eq_or_ne b F.root).elim (· ▸ root) fun n => step b n (h _ (F.depth_lt n))

variable [Fintype ι] [DecidableEq ι]

@[irreducible] def order : List ι := F.edges.toList.mergeSort fun b c => F.depth c ≤ F.depth b

theorem order_perm : F.order.Perm F.edges.toList := by unfold order; exact List.mergeSort_perm ..

@[simp] theorem mem_order : b ∈ F.order ↔ b ≠ F.root := by simp [F.order_perm.mem_iff]

@[to_additive] theorem prod_order {M : Type*} [CommMonoid M] (f : ι → M) : (F.order.map f).prod = ∏ b ∈ F.edges, f b := by
  simp [(F.order_perm.map f).prod_eq]

theorem pairwise_order : F.order.Pairwise fun b c => c ≠ b ∧ F.up c ≠ b := by
  have s : F.order.Pairwise fun b c => decide (F.depth c ≤ F.depth b) := by unfold order; exact List.pairwise_mergeSort (by grind) (by grind) _
  refine (s.and (F.order_perm.nodup_iff.2 (nodup_toList _))).imp_of_mem fun _ m h => ?_
  have := F.depth_lt (F.mem_order.1 m); grind

variable [Datum] {ψ : ι → Gt → ℝ} {Y : Set Gt} {p : ι → ℝ}

def thick (ψ : ι → Gt → ℝ) (h : ι → Gt) (b : ι) : ℝ := if b = F.root then 0 else ψ b ((h b)⁻¹ * h (F.up b))

end SteinbergRankThree.Lam.Rooted
