import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import GaussianModel.Foundations.Galois.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Ordinary
open Galois Lin.Sub Filter Topology
open Laurent (Op)

variable {K L : Lin} [Tensor K] [Tensor L] {ι κ B : Type} [Finite ι] [Finite κ] [Finite B] {X Y : L.Sub ι}

theorem eq_top_of_on {Z : L.Sub Unit} (o : On ∅ Z) (n : Z ≠ ⊥) : Z = ⊤ := by
  have := (On.indep o o (by simp)).rk_inf
  rw [inf_idem, left_eq_mul₀ (mt rk_eq_zero.1 n)] at this; exact eq_of_le_of_rk_le le_top (by simp [this])

abbrev coord (i : ι) : Mat ι Unit := .pull fun _ => i

theorem exists_pivot (o : On ∅ X) (n : X ≠ ⊥) : ∃ i, X.map (coord i) = ⊤ := by
  by_contra! h
  exact n (bot_unique fun x m => funext fun i => by simpa [funext_iff] using (not_imp_comm.1 (eq_top_of_on ((On ∅).map o)) (h i)).le ⟨x, m, rfl⟩)

theorem rk_pivot {i} (h : X.map (coord i) = ⊤) : rk (X ⊓ ker (coord i)) + 1 = rk X := by simpa [h] using rk_exact (coord i) X

theorem mem_of_numbers {P Q : Class L} (h : ∀ a : Op L, On ∅ a.graph → P a.graph → Q a.graph) (o : On ∅ X) (p : P X) : Q X := by
  obtain ⟨n, l⟩ := exists_nat_gt (rk X)
  induction n generalizing X with
  | zero => exact (l.not_ge (by simp)).elim
  | succ n ih =>
  replace ih {i} (h : X.map (coord i) = ⊤) : Q (X ⊓ ker (coord i)) := ih (by in_class) (by in_class) (by simpa [← rk_pivot h] using l)
  obtain rfl | b := eq_or_ne X ⊥; · exact Q.bot
  obtain ⟨i, t⟩ := exists_pivot o b
  obtain z | b := eq_or_ne (X ⊓ ker (coord i)) ⊥
  · replace z (x) (m : x ∈ X) (e : x i = 0) : x = 0 := z.le (by simpa [funext_iff, e])
    let f (j : ι) : Mat ι (Unit ⊕ Unit) := .pull (Sum.elim (fun _ => i) fun _ => j)
    have mem (j v) : v ∈ X.map (f j) ↔ ∃ x ∈ X, x i = v (.inl ()) ∧ x j = v (.inr ()) := by simp [f, funext_iff, Unique.forall_iff]
    convert Q.inter fun j => Q.comap (f := f j) (X := X.map (f j)) ?_
    · refine le_antisymm (fun x m => mem_inter.2 fun j => by exact ⟨x, m, rfl⟩) fun x m => ?_
      choose y m a b using fun j => (mem j _).1 (mem_inter.1 m j)
      simp only [f, Mat.pull_app, Sum.elim_inl, Sum.elim_inr] at a b
      convert m i; ext j; rw [← b, sub_eq_zero.1 (z _ (sub_mem (m j) (m i)) (by simp [a]))]
    obtain ⟨a, e⟩ := (Op.exists_graph (Γ := X.map (f j))).2 ⟨by rw [← t]; ext; simp [f],
      bot_unique fun v m => let ⟨x, m, a, b⟩ := (mem j _).1 m; funext fun _ => by simpa [z x m (by simpa using a)] using b.symm⟩
    exact e ▸ h a (e ▸ (On ∅).map o) (e ▸ P.map p)
  obtain ⟨j, s⟩ := exists_pivot (by in_class) b
  convert Q.sup (ih t) (ih (top_unique (s.ge.trans (map_mono _ inf_le_left))))
  rw [inf_comm X (ker (coord j)), ← sup_inf_assoc_of_le _ inf_le_left, ← Lin.Sub.comap_map, s]; simp

variable (L) in
def numbers : Subring (Op L) := FixedPoints.subring (Op L) (Equiv.Perm Site)

theorem mem_numbers {a : Op L} : a ∈ numbers L ↔ On ∅ a.graph := by
  rw [on_iff Set.countable_empty]; exact forall_congr' fun g => by simp [← Op.graph_inj]

def mapNumbers (σ : SitedFieldEmbedding K L) : numbers K →+* numbers L := (Op.mapHom σ.toHom).restrict _ _ (by simp [mem_numbers])

@[simp] theorem graph_mapNumbers (σ : SitedFieldEmbedding K L) (a) : (mapNumbers σ a).1.graph = σ a.1.graph := Op.graph_map ..

def entries (Φ : L.Sub (B ⊕ Unit)) (X : L.Sub ι) : L.Sub (ι × B) := pack (packAlong _ Φ) ((unpack (packAlong ι Φ) X).left B)

variable {Φ : L.Sub (B ⊕ Unit)}

@[simp] theorem map_entries (σ : SitedFieldEmbedding L K) : σ (entries Φ X) = entries (σ Φ) (σ X) := by simp [entries]

omit [Tensor L] in
theorem entries_mem {P : Class L} (h : P Φ) (x : P X) : P (entries Φ X) := P.pack (P.packAlong h) (P.left (P.unpack (P.packAlong h) x))

section
variable (h : IsPacking Φ)
include h

omit [Tensor L] in
theorem unpack_entries (X : L.Sub ι) : unpack (packAlong _ Φ) (entries Φ X) = (unpack (packAlong ι Φ) X).left B :=
  ((h.along _).unpack_pack _).trans (inf_eq_left.2 fun _ m => mem_pow.2 fun p => mem_pow.1 ((h.along ι).unpack_le X (mem_left.1 m p.2)) p.1)

theorem mem_of_entries {P : Class L} (m : P Φ) (x : P (entries Φ X)) : P X := by
  have := h.nonempty
  rw [← (h.along ι).pack_unpack X]; refine P.pack (P.packAlong m) ?_
  convert P.comap (f := .pull Prod.fst) (P.unpack (P.packAlong m) x)
  ext; simp [unpack_entries h]

end

end GaussianFoundations.Nullstellensatz.Ordinary
