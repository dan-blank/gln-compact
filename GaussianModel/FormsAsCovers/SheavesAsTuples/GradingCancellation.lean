import GaussianModel.FormsAsCovers.SheavesAsTuples.MeanOfGradings

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L} {P P' : L.Sub Unit}
  {ι : Type} [Fintype ι] {η : ℝ} {g : ℕ → Laurent.Sym} {π : ℕ → L.Sub Unit} {n m : ℕ}

omit [Tensor L] [Complete L] [Products L] in
theorem range_mul_idem {p c : Op L} (i : p * p = p) (k : c * c = c) (h : Commute p c) : (p * c).range = p.range ⊓ c.range :=
  le_antisymm (le_inf Op.range_mul_le (h.eq ▸ Op.range_mul_le)) fun v m =>
    Op.mem_range.2 ⟨v (), by rw [Op.mul_apply, (Op.mem_range_idem k).1 m.2, (Op.mem_range_idem i).1 m.1]⟩

omit [Complete L] [Products L] in
theorem on_range {S} {c : Op L} (l : Lies S c) : On S c.range := Class.map _ (Op.lies_iff.1 l)

def Embeds (p : Op L) (α β : Fin m → Op L) : Prop := ∀ t u, β t * α u * p = if t = u then p else 0

variable (d : Pairwise (Disjoint on fun s => g s '' M.sites)) (o : ∀ s, On M.sites (π s))
include d o

omit [Complete k] [Products k] [Complete L] [Products L] in
theorem on_others {s} {F : Finset ℕ} (h : s ∉ F) : On (g s '' M.sites)ᶜ (F.inf fun i => perm (g i) (π i)) :=
  Class.finsetInf _ fun i m => On.mono (On.image (o i) (g i)) (d (ne_of_mem_of_not_mem m h)).subset_compl_right

theorem rk_product : rk (product g π n) = ∏ s ∈ range n, rk (π s) := by
  induction n with
  | zero => simp [product]
  | succ n h =>
    rw [prod_range_succ_comm, ← h, product, range_add_one, inf_insert, Indep.rk_inf ⟨_, On.image (o n) (g n), on_others d o notMem_range_self⟩]
    simp [product]

variable {G : Grading (up j '' (M.pow g n).ring) (product g π n)} (steps : ∀ l, ∃ D, Definable (M.pow g n).ring D ∧ G.step l = product g π n ⊓ j D)
include steps

end FormsAsCovers.Tuples
