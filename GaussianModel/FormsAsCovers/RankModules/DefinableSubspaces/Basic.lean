import GaussianModel.FormsAsCovers.RankModules.Defs
import GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.ImageRanks

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)

section
variable {L : Lin} [Ranked L] {A : Set (Op L)}

theorem lipschitz_img (a : Op L) : LipschitzWith 1 (img a) := .of_dist_le_mul fun X Y => by
  simpa [dist_eq_excess_add_excess] using add_le_add (Stable.exc_img_img_le a X Y) (Stable.exc_img_img_le a Y X)

theorem definable_sup {α : Type*} {s : Finset α} {X : α → L.Sub Unit} (h : ∀ i ∈ s, Definable A (X i)) : Definable A (s.sup X) :=
  Finset.sup_induction .bot (fun _ x _ y => x.sup y) h

theorem definable_inf {α : Type*} {s : Finset α} {X : α → L.Sub Unit} (h : ∀ i ∈ s, Definable A (X i)) : Definable A (s.inf X) :=
  Finset.inf_induction .top (fun _ x _ y => x.inf y) h

theorem definable_countable {X} (h : Definable A X) : ∃ B ⊆ A, B.Countable ∧ Definable B X := by
  induction h with
  | bot => exact ⟨∅, by simp, by simp, .bot⟩
  | top => exact ⟨∅, by simp, by simp, .top⟩
  | img m _ h => obtain ⟨B, l, c, d⟩ := h; exact ⟨_, Set.insert_subset m l, c.insert _, .img (.inl rfl) (d.mono (Set.subset_insert ..))⟩
  | pre m _ h => obtain ⟨B, l, c, d⟩ := h; exact ⟨_, Set.insert_subset m l, c.insert _, .pre (.inl rfl) (d.mono (Set.subset_insert ..))⟩
  | sup _ _ h k =>
    obtain ⟨B, l, c, d⟩ := h; obtain ⟨B', l', c', d'⟩ := k
    exact ⟨_, Set.union_subset l l', c.union c', .sup (d.mono Set.subset_union_left) (d'.mono Set.subset_union_right)⟩
  | inf _ _ h k =>
    obtain ⟨B, l, c, d⟩ := h; obtain ⟨B', l', c', d'⟩ := k
    exact ⟨_, Set.union_subset l l', c.union c', .inf (d.mono Set.subset_union_left) (d'.mono Set.subset_union_right)⟩
  | lim _ t h =>
    choose B l c d using h
    exact ⟨_, Set.iUnion_subset l, Set.countable_iUnion c, .lim (fun n => (d n).mono (Set.subset_iUnion B n)) t⟩

end

section
variable {L : Lin} [Tensor L] {A B : Set (Op L)} {X : L.Sub Unit} {S T : Set Site} {a : Op L} {g : Laurent.Sym}

theorem off_subset : off A T ⊆ A := fun _ h => h.1

theorem pre_copy (g : Laurent.Sym) : pre (g • a) (perm g X) = perm g (pre a X) := pre_map (perm g).toHom

theorem definable_copy (h : Definable A X) (l : ∀ a ∈ A, g • a ∈ B) : Definable B (perm g X) := h.map (perm g) l

theorem definable_on (h : Definable A X) (l : ∀ a ∈ A, Lies S a) : On S X := by
  obtain ⟨B, s, c, d⟩ := definable_countable h
  have := c.to_subtype
  obtain ⟨T, t, c, e⟩ := lies_pi.2 fun b : B => l b (s b.2)
  refine ⟨T, t, c, fun g f => ?_⟩
  have e {b} (m : b ∈ B) : g • b = b := congrFun (e g f) ⟨b, m⟩
  clear h
  induction d with
  | bot => simp
  | top => simp
  | img m _ h => rw [← img_smul, h, e m]
  | pre m _ h => rw [← pre_copy, h, e m]
  | sup _ _ h k => rw [Hom.map_sup, h, k]
  | inf _ _ h k => rw [Hom.map_inf, h, k]
  | lim _ t h => exact tendsto_nhds_unique (((perm g).isometry.continuous.tendsto _).comp t) (t.congr fun n => (h n).symm)

def Shared (A : Set (Op L)) (S : Set Site) : Prop := ∀ ⦃g : Laurent.Sym⦄, (∀ s ∈ S, g s = s) → ∀ a ∈ A, g • a ∈ A

theorem Shared.avoid (s : Shared A S) (cS : S.Countable) (cT : T.Countable) (d : Disjoint S T) (h : Definable A X) (o : On Tᶜ X) :
    Definable (off A T) X := by
  obtain ⟨B, l, c, h⟩ := definable_countable h
  have := c.to_subtype
  obtain ⟨R, r, cR, e⟩ := o
  obtain ⟨g, f, o⟩ := Stable.exists_copy (cS.union cR) cT fun b : B => b.1
  rw [← e g fun s m => f s (.inr m)]
  exact definable_copy h fun a m => ⟨s (fun s m => f s (.inl m)) a (l m), (o.apply ⟨a, m⟩).mono (by grind)⟩

end

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L} {T : Set Site}
  {X : k.Sub Unit}

theorem shared_ring (M : Mod k) : Shared (M.ring : Set (Op k)) M.sites := fun g f a m => by
  obtain ⟨_, ⟨θ, rfl⟩, l, e⟩ := OpField.swaps g _ (fun _ => a) M.countable f
  have l' : Lies M.sitesᶜ (θ⁻¹).1 := l.of fun h e => (θ.inv_eq_of_mul_eq_one_left (by
    conv_lhs => rw [← e, ← smul_mul', θ.inv_mul, smul_one])).symm
  rw [← θ.mul_inv_cancel_right (g • a), ← e 0]
  exact mul_mem (mul_mem (M.mem_of_lies l) m) (M.mem_of_lies l')

theorem lies_copy_compl {α : Type*} [MulAction Laurent.Sym α] {x : α} {g : Laurent.Sym} (l : Lies Tᶜ x) (f : ∀ s ∈ T, g s = s) :
    Lies Tᶜ (g • x) :=
  (l.image g).mono (by rintro _ ⟨s, n, rfl⟩ m; exact n (g.injective (f _ m) ▸ m))

theorem keeps_up {a : Op k} : Keeps (up j a) (j X) ↔ Keeps a X := by rw [Keeps, img_up]; exact j.le_iff

theorem exists_units (k : Lin) [Tensor k] [Complete k] [Products k] (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : T.Countable) :
    ∃ E : ι → ι → Op k, (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧ ∑ i, E i i = 1 ∧ ∀ i j, Lies Tᶜ (E i j) := by
  obtain ⟨E, mul, one, -⟩ := exists_matrix_units (Op k) ι
  obtain ⟨γ, -, l⟩ := (Lies.of_fixed (x := (1 : Op k)) smul_one).exists_copy c (Nominal.lies E)
  exact ⟨γ • E, fun _ _ _ _ => by simp [← smul_mul', mul], by simp only [Pi.smul_apply, ← Finset.smul_sum, one, smul_one],
    fun i => (l.apply i).apply⟩

theorem exists_fraction (k : Lin) [Tensor k] [Complete k] [Products k] {r : ℝ} (p : 0 ≤ r) (l : r ≤ 1) (c : T.Countable) :
    ∃ e : Op k, e * e = e ∧ Lies Tᶜ e ∧ ‖e‖ = r := by
  obtain ⟨e, i, n⟩ := exists_idempotent (Op k) p l
  obtain ⟨γ, -, l⟩ := (Lies.of_fixed (x := (1 : Op k)) smul_one).exists_copy c (Nominal.lies e)
  exact ⟨γ • e, by rw [← smul_mul', i], l, by simpa⟩

theorem rk_img_mul {a e : Op k} (l : Lies T a) (l' : Lies Tᶜ e) (o : On T X) : rk (img (a * e) X) = rk (img a X) * ‖e‖ := by
  have := Stable.img_mul_inf l l' o (Class.top _)
  rw [inf_top_eq] at this
  rw [this, Stable.rk_inf (Stable.on_img l o) (Stable.on_img l' (Class.top _)), img_top, Op.rk_range]

end FormsAsCovers.Labels
