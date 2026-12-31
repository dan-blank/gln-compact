import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Comparison
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.TermOrders
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.PermutationInvariance

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Finset
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {V : Hodge.Variety F} {B : Fibre V.const} {a : Letters F} {f g u u' : B.Arc → ℝ≥0∞}

structure Blocks (n : ℕ) (Y Z : systems V.const) (I J : B.κ.Sub Unit) where
  (S T : Set Site)
  (N A : F.Sub Unit)
  g : ℕ → Equiv.Perm Site
  countable : S.Countable ∧ T.Countable
  pairwise : Pairwise fun a b => Disjoint (g a '' T) (g b '' T)
  off (i : ℕ) : Disjoint S (g i '' T)
  base : On S N ∧ On S A
  letter : On T Y.1.source ∧ On T Y.1.kernel
  ideals : On T I ∧ On T J
  const : V.const N
  pos : 0 < exc N A
  source : Z.1.source = N ⊓ (range n).inf fun i => perm (g i) Y.1.source
  kernel : Z.1.kernel = A ⊔ (range n).sup fun i => perm (g i) Y.1.kernel

namespace Blocks
variable {n : ℕ} {Y Z : systems V.const} {I J : B.κ.Sub Unit}

theorem nonempty (d : Y ^ n ∣ Z) (I J : B.κ.Sub Unit) : Nonempty (Blocks n Y Z I J) := by
  obtain ⟨P, rfl⟩ := d
  obtain ⟨T, t, x, y⟩ := Sys.exists_sites Y.1.source Y.1.kernel
  obtain ⟨U, u, i, j⟩ := Sys.exists_sites I J
  obtain ⟨l⟩ := Layout.nonempty P.1 (t.union u)
  have o := Sys.over_sys.1 (l.sys_eq.symm ▸ P.2)
  obtain ⟨p, s, k⟩ := (sys_eq_iff (N' := (Y ^ n * P).1.source) (A' := (Y ^ n * P).1.kernel)).1
    ((l.sys_source (On.inl x) (On.inl y) n).trans (by simp [mul_comm]))
  have e (a) : (p * l.g a) '' (T ∪ U) = p '' (l.g a '' (T ∪ U)) := Set.image_comp p (l.g a) _
  exact ⟨p '' l.S, T ∪ U, perm p l.N, perm p l.A, (p * l.g ·), ⟨l.countable.image p, l.countable'⟩,
    fun a b n => by simpa only [e, Set.disjoint_image_iff p.injective] using l.copies.pairwise n,
    fun a => by simpa only [e, Set.disjoint_image_iff p.injective] using l.copies.shared a, ⟨On.image l.on_N p, On.image l.on_A p⟩, ⟨On.inl x, On.inl y⟩,
    ⟨On.inr i, On.inr j⟩, V.const.perm_mem p o.1, by simpa using o.2.2, by rw [← s]; simp [Layout.source, perm_mul], by rw [← k]; simp [Layout.kernel, perm_mul]⟩

variable (b : Blocks n Y Z I J) (C : ℕ → B.κ.Sub Unit)

end Blocks

variable {K L I J : ℝ → ℝ → B.κ.Sub Unit}

theorem Above.sup (x : B.Above a u K) (y : B.Above a u L) : B.Above a u (K ⊔ L) := by
  refine ⟨fun δ p s => sup_le (x.le δ p s) (y.le δ p s), fun w c l => ?_⟩
  refine squeeze_zero' (.of_forall (·.2.2.cdf_nonneg)) ?_ (((x.above w c l).add (y.above w c l)).trans_eq (by rw [add_zero]))
  exact (eventually_mem_nhdsWithin.prod_inl _).mono fun p z => p.2.2.cdf_sup_le (a.power _ _).2.1 (x.le _ z _) (y.le _ z _)

theorem Ideals.sup {I J} (i : B.Ideals a f I) (j : B.Ideals a g J) : B.Ideals a (f ⊓ g) (I ⊔ J) :=
  ⟨fun s => sup_le (i.le s) (j.le s), fun w c l => (min_lt_iff.1 l).elim
    (fun l => (i.under w c l).squeeze tendsto_const_nhds (fun p => p.2.cdf_mono le_sup_left le_rfl) fun p => p.2.cdf_le_one)
    fun l => (j.under w c l).squeeze tendsto_const_nhds (fun p => p.2.cdf_mono le_sup_right le_rfl) fun p => p.2.cdf_le_one⟩

variable [Complete F] [DecidableEq (B.Arc → ℝ≥0∞)]

end SteinbergRankThree.Gauss.Fibre
