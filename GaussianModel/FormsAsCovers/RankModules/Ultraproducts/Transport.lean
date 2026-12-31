import GaussianModel.FormsAsCovers.RankModules.Defs

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {ι : Type} {M M' : Kron k ι} {j : SitedFieldEmbedding k L}
  {g : Laurent.Sym} {P P' X : L.Sub Unit} {η ρ : ℝ}

namespace Kron

structure IsCopy (g : Laurent.Sym) (M M' : Kron k ι) : Prop where
  sites : M'.sites = g '' M.sites
  spare : M'.spare = g '' M.spare
  ring {a} : g • a ∈ M'.ring ↔ a ∈ M.ring
  letter (i) : M'.letter i = g • M.letter i
  p : M'.p = g • M.p
  q : M'.q = g • M.q
  l : M'.l = M.l

theorem exists_isCopy (M : Kron k ι) (g : Laurent.Sym) : ∃ M', IsCopy g M M' :=
  have r {a} : g • a ∈ (M.copy g).ring ↔ a ∈ M.ring := by simp
  ⟨{ M.copy g with
      spare := g '' M.spare
      spare_countable := M.spare_countable.image g
      disjoint := Set.disjoint_image_of_injective g.injective M.disjoint
      letter i := g • M.letter i
      letter_mem i := r.2 (M.letter_mem i)
      letter_lies i := ((M.letter_lies i).image g).mono (Set.image_union ..).le
      p := g • M.p
      q := g • M.q
      p_mem := ⟨r.2 M.p_mem.1, Lies.image M.p_mem.2 g⟩
      q_mem := ⟨r.2 M.q_mem.1, Lies.image M.q_mem.2 g⟩
      p_idem := by rw [← smul_mul', M.p_idem]
      q_idem := by rw [← smul_mul', M.q_idem]
      l := M.l
      l_mem := M.l_mem }, rfl, rfl, r, fun _ => rfl, rfl, rfl, rfl⟩

theorem exists_standard_copy (M : Kron k ι) {u : Prop × ℕ → Site} (i : u.Injective) :
    ∃ g M', IsCopy g M M' ∧ M'.sites ⊆ .range (fun n => u (True, n)) ∧ M'.spare ⊆ .range fun n => u (False, n) := by
  obtain ⟨c, h⟩ := Set.countable_iff_exists_injOn.1 (M.countable.union M.spare_countable)
  obtain ⟨g, e⟩ := Site.exists_extend (M.countable.union M.spare_countable) (f := fun s => u (s ∈ M.sites, c s))
    fun _ a _ b e => h a b (congrArg Prod.snd (i e))
  obtain ⟨M', h⟩ := M.exists_isCopy g
  refine ⟨g, M', h, h.sites ▸ Set.image_subset_iff.2 fun s m => ⟨c s, ?_⟩, h.spare ▸ Set.image_subset_iff.2 fun s m => ⟨c s, ?_⟩⟩
  · simp [e s (.inl m), m]
  · simp [e s (.inr m), M.disjoint.notMem_of_mem_right m]

namespace IsCopy
variable (h : IsCopy g M M')
include h

theorem symm : IsCopy g⁻¹ M' M :=
  ⟨by simp [h.sites], by simp [h.spare], by simp [← h.ring], by simp [h.letter], by simp [h.p], by simp [h.q], h.l.symm⟩

theorem exists_mem_own_smul_eq {a} (m : a ∈ own M'.toMod) : ∃ b ∈ own M.toMod, g • b = a :=
  ⟨g⁻¹ • a, ⟨h.symm.ring.2 m.1, (Lies.image m.2 g⁻¹).mono h.symm.sites.ge⟩, by simp⟩

theorem tilt : M'.tilt j (perm g X) = M.tilt j X := by simp only [Kron.tilt, h.p, h.q, h.l, map_smul, img_smul, Emb.rk_eq]

theorem isSub (s : M.IsSub j P) : M'.IsSub j (perm g P) :=
  ⟨h.sites ▸ On.image s.lies g, fun m => by simpa using (s.keeps (h.symm.ring.2 m)).smul g⟩

theorem rational {Y} (r : M.Rational Y) : M'.Rational (perm g Y) :=
  ⟨r.definable.map _ fun _ m => ⟨h.ring.2 m.1, (m.2.image g).mono (by rw [h.spare, Equiv.image_compl])⟩, fun m => by
    obtain ⟨a, o, rfl⟩ := h.exists_mem_own_smul_eq m; exact (r.keeps o).smul g⟩

end IsCopy
end Kron
end FormsAsCovers.Labels
