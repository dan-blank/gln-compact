import GaussianModel.MaassForms.Classes.Hull.BoundedSlopes

noncomputable section
namespace Maass.Product
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function
open Hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι ι' : Type} [Fintype ι] [Fintype ι'] {V : Product Ω ι} {X Y : Sys Ω} {K K' B : Ω.Sub Unit} {a t t' : ι → ℝ} {i : ι}
  {Λ : ℝ} {T : Frame Ω (V.curve i).G (V.curve i).P}

theorem linear_iff : V.Linear (sys K B) t ↔ V.const K ∧ V.field B ∧ ∃ A, Split V A t ∧ K ⊓ B = K ⊓ Finset.univ.sup A := by
  constructor
  · rintro ⟨K, N, A, R, k, d, ⟨B, e, y, f⟩, h⟩
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
    choose _ l _ o n m b p h using h
    exact ⟨by simpa, by simpa, _, Split.perm ⟨fun i j k => On.indep (o i) (o j) (d k), m, fun i => .of_le (b i) (p i) (V.const_le_var i (n i)) (l i) (h i)⟩ g,
      by simpa using congrArg (perm g ·) f⟩
  · rintro ⟨k, y, A, h, e⟩
    obtain ⟨R, d, o⟩ := Hull.exists_disjoint h.indep
    exact ⟨K, fun _ => ⊤, A, R, k, d, ⟨B, rfl, y, e⟩, fun i =>
      ⟨le_top, le_top, Class.top _, o i, Class.top _, h.mem i, (h.low i).bdl, (h.low i).nonneg, fun _ b l _ => (h.low i).le b l⟩⟩

namespace Linear

theorem exists_split {S : Set Site} (x : V.Linear (sys K B) t) (c : S.Countable) (o : On Sᶜ K) (o' : On Sᶜ B) :
    ∃ A, Split V A t ∧ K ⊓ B = K ⊓ Finset.univ.sup A ∧ ∀ i, On Sᶜ (A i) := by
  obtain ⟨-, -, A, h, e⟩ := linear_iff.1 x
  obtain ⟨g, f, k⟩ := exists_perm_off_family c (X := ![K, B]) (Fin.forall_fin_two.2 ⟨o, o'⟩) A
  exact ⟨_, h.perm g, by simpa [show perm g K = K from f 0, show perm g B = B from f 1] using congrArg (perm g ·) e, k⟩

theorem ht_le (x : V.Linear (sys K B) t) (i) : (V.var i).Subbundle₃ (K ⊓ B) ∧ V.ht i (K ⊓ B) ≤ t i * exc K B := by
  obtain ⟨k, -, A, h, e⟩ := linear_iff.1 x
  obtain ⟨b, z⟩ := (V.var i).const_iff.1 (V.const_le_var i k)
  rw [excess_eq_rank_sub_rank_inf₂, e, ← excess_eq_rank_sub_rank_inf₂]
  exact ⟨Class.inf _ b (h.low_sup i).bdl, by simpa [z] using (h.low_sup i).ht_le b⟩

theorem nonneg (x : V.Linear X t) : 0 ≤ t := by
  obtain ⟨K, B, rfl⟩ := X.exists_rep
  obtain ⟨-, -, _, h, -⟩ := linear_iff.1 x
  exact fun i => (h.low i).nonneg

theorem «over» (x : V.Linear X t) (p : 0 < X.rank) : X.Over V.const V.field := by
  obtain ⟨k, y, -⟩ := linear_iff.1 (X.sys_source.symm ▸ x : V.Linear (sys X.source X.kernel) t)
  exact ⟨k, y, p⟩

theorem fixed (x : V.Linear X t) (p : 0 < X.rank) : V.Fixed X :=
  have o := x.over p
  ⟨o, V.finiteHeight_iff₂.2 ⟨Class.inf _ (V.const_le o.source) o.kernel, fun i => (ht_le (t := t) (by simpa) i).1⟩⟩

theorem degree_le (x : V.Linear X t) (i) : (V.var i).degree X ≤ t i := div_le_of_le_mul₀ X.rank_nonneg (x.nonneg i) (ht_le (by simpa) i).2

theorem mono (x : V.Linear X t) (l : t ≤ t') : V.Linear X t' := by
  obtain ⟨K, B, rfl⟩ := X.exists_rep
  obtain ⟨k, y, A, h, e⟩ := linear_iff.1 x
  exact linear_iff.2 ⟨k, y, A, ⟨h.indep, h.mem, fun i => (h.low i).mono (l i)⟩, e⟩

theorem of_const (k : V.const K) : V.Linear (sys K ⊥) 0 :=
  linear_iff.2 ⟨k, Class.bot _, fun _ => ⊥, ⟨fun _ _ _ => by simp, fun _ => Class.bot _, fun _ => .of_const (Class.bot _)⟩, by simp⟩

theorem one : V.Linear 1 0 := of_const (Class.top _)

theorem congr {B'} (x : V.Linear (sys K B) t) (b : V.field B') (e : K ⊓ B' = K ⊓ B) : V.Linear (sys K B') t := by
  rw [linear_iff] at x ⊢; exact ⟨x.1, b, e ▸ x.2.2⟩

theorem sub (x : V.Linear (sys K B) t) (k : V.const K') (l : K' ≤ K) : V.Linear (sys K' B) t := by
  obtain ⟨-, y, A, h, e⟩ := linear_iff.1 x
  exact linear_iff.2 ⟨k, y, A, h, by order⟩

theorem mul (x : V.Linear X t) (y : V.Linear Y t') : V.Linear (X * Y) (t + t') := by
  obtain ⟨K, B, K', B', S, c, o, o', r, r', rfl, rfl⟩ := X.exists_pair Y
  obtain ⟨A', h', e', a'⟩ := y.exists_split c r r'
  obtain ⟨R, l, c', q⟩ := On.exists_countable_family (S := Sᶜ) (X := Sum.elim ![K', B'] A') (by simp [*])
  have q₀ : On R K' := q (.inl 0)
  have q₁ : On R B' := q (.inl 1)
  have q₂ : On R (Finset.univ.sup A') := Class.finsetSup _ fun i _ => q (.inr i)
  obtain ⟨A, h, e, a⟩ := x.exists_split c' (by apart) (by apart)
  have : On Rᶜ (Finset.univ.sup A) := by in_class
  have d i j : Indep (A' i) (A j) := On.indep_compl (q (.inr i)) (a j)
  obtain ⟨_, _, -⟩ := linear_iff.1 x; obtain ⟨_, _, -⟩ := linear_iff.1 y
  rw [sys_mul o o' r r']
  refine linear_iff.2 ⟨by inside, by inside, A ⊔ A', ⟨fun i j n => ((h.indep n).sup_right (d j i).symm).sup_left ((d i j).sup_right (h'.indep n)),
    fun i => Class.sup _ (h.mem i) (h'.mem i), fun i => (h.low i).sup (h'.low i) (d i i).symm⟩, ?_⟩
  rw [Finset.sup_sup, kernel_inf_sup o o' r r', kernel_inf_sup (S := Rᶜ) (by apart) this (by simpa) (by rwa [compl_compl]), e, e']

theorem pow (x : V.Linear X t) (n : ℕ) : V.Linear (X ^ n) ((n : ℝ) • t) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ, add_smul] using ih.mul x

theorem prod {α : Type*} {s : Finset α} {X : α → Sys Ω} {t : α → ι → ℝ} (h : ∀ j ∈ s, V.Linear (X j) (t j)) : V.Linear (∏ j ∈ s, X j) (∑ j ∈ s, t j) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons j s k ih => rw [Finset.forall_mem_cons] at h; simpa using h.1.mul (ih h.2)

theorem push [DecidableEq ι] (x : V.Linear X t) (m : T ∈ V.frames i) : V.Linear ((V.var i).push T X) (update t i 0) := by
  obtain ⟨K, B, o, o', rfl⟩ := exists_off X T
  obtain ⟨A, h, e, a⟩ := x.exists_split T.countable o o'
  obtain ⟨k, y, -⟩ := linear_iff.1 x
  have d {j} (n : i ≠ j) : Indep ((V.var i).Γ T (A i)) (A j) := by have := h.indep n; have := a j; clear a; apart
  rw [Curve.Var.push_sys _ o o']
  refine linear_iff.2 ⟨by inside, by inside, update A i ((V.var i).Γ T (A i)), ⟨fun j l n => ?_, fun j => ?_, fun j => ?_⟩, ?_⟩
  · have := h.indep n; have := fun j n => (@d j n).symm; grind
  · obtain rfl | n := eq_or_ne j i
    · simpa using V.fieldOn_mono Set.sdiff_subset (V.fieldOn_Γ m (h.mem j) (a j))
    · simpa [n] using h.mem j
  · obtain rfl | n := eq_or_ne j i
    · simpa using Low.of_const ((V.var j).const_Γ T (A j))
    · simpa [n] using h.low j
  apply_fun (V.var i).Γ T at e
  rw [Γ_inf m (by inside) y o o', Γ_inf m (by inside) (h.field _) o (by in_class), Γ_const m (by inside) o, ← Finset.insert_compl_self i, Finset.sup_insert,
    Γ_sup_const m (Hull.field_of_fieldOn (h.mem i)) (const_sup h.mem (by simp)) (indep_sup h.indep (by simp)) (a i) (by in_class), Lin.Sub.pow_unit] at e
  rw [← Finset.insert_compl_self i, Finset.sup_insert, update_self, Finset.sup_congr (g := A) rfl (by simp +contextual)]; order

theorem hilbertOn_le (x : V.Linear (sys K B) t) (p : 0 ≤ a) {B'} (b : V.field B') :
    V.hilbertOn .univ K B a ≤ V.hilbertOn .univ K B' a + (∏ i, (a i + t i)) * exc (K ⊓ B') B := by
  obtain ⟨k, y, A, h, e⟩ := linear_iff.1 x
  have := h.sectionRankOn_le (s := .univ) (N := ⊥) (B := K ⊓ B') p (Class.bot _) (by simp) (by inside)
  rw [bot_sup_eq, excess_eq_rank_sub_rank_inf₂, inf_right_comm, ← e, inf_right_comm, ← excess_eq_rank_sub_rank_inf₂] at this
  grw [sectionRankOn_mono (A := K ⊓ B' ⊓ B) (B := K ⊓ B) (by inside) (by inside) (by order)] at this
  unfold hilbertOn; linarith

theorem prod_nonneg (x : V.Linear X t) (p : 0 ≤ a) : 0 ≤ ∏ i, (a i + t i) := Finset.prod_nonneg fun i _ => add_nonneg (p i) (x.nonneg i)

theorem hull_eq (x : V.Linear X t) (p : 0 ≤ a) (l : ∏ i, (a i + t i) ≤ Λ) : V.hull X a Λ = V.hilbert X a := by
  obtain ⟨K, B, rfl⟩ := X.exists_rep
  obtain ⟨k, y, -⟩ := linear_iff.1 x
  have q := (x.prod_nonneg p).trans l
  rw [hull_sys k y q, hilbert_sys k y]; congr 1
  refine (hullOn_le_hilbertOn k q (by simpa)).antisymm (le_hullOn fun B' b => (x.hilbertOn_le p (Hull.field_of_fieldOn b)).trans ?_)
  gcongr <;> simp

end Linear
end Maass.Product
