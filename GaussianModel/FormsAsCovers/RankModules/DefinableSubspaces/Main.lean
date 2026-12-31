import GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.HallLemma
import GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.Shadow
import GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.SemistableOperators
import GaussianModel.FormsAsCovers.SheavesAsTuples.Main

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {ι : Type} {M : Kron k ι} {j : SitedFieldEmbedding k L}
  {P : L.Sub Unit} {Y : k.Sub Unit} {W : Set Site} {γ η : ℝ}

theorem shades_of_solved {M N : Mod k} (c : W.Countable) (d : Disjoint M.sites W) (r : rk Y = rk P)
    (le : ∀ {C}, Definable (off M.ring W) C → rk (P ⊓ j C) ≤ rk (Y ⊓ C)) (h : ∀ u ∈ N.ring, Solved M (.id _) u ∧ Lies Wᶜ u) :
    N.DominatesIntersectionRanks j P (j Y) := by
  have l {C} (x : Definable M.ring C) (o : On Wᶜ C) : rk (P ⊓ j C) ≤ rk (j Y ⊓ j C) := by
    rw [← Hom.map_inf, Emb.rk_eq]; exact le ((shared_ring M).avoid M.countable c d x o)
  have o {u} (m : u ∈ N.ring) : On Wᶜ u.graph := Op.lies_iff.1 (h u m).2
  refine ⟨by simpa using r, fun {u} m => ?_, fun {u} m => ?_⟩
  · have : Definable M.ring u.ker := by simpa using ((h u m).1.definable (A := M.ring) (fun _ => id) .bot).2
    simpa [Op.ker] using l this (Class.comap (f := .inl) _ (o m))
  · have : Definable M.ring u.range := by simpa using ((h u m).1.definable (A := M.ring) (fun _ => id) .top).1
    simpa [Op.range] using l this (Class.map (f := .snd) _ (o m))

theorem Kron.exists_shadow (h : M.IsSub j P) (c : W.Countable) (i : W.Infinite) (d : Disjoint (M.sites ∪ M.spare) W) :
    ∃ Y, M.IsShadow j W P Y := by
  have d' := d.mono_left Set.subset_union_left
  have t := M.disjoint
  obtain ⟨Y, y, o, r, le⟩ := exists_definable_shadow j h.lies i d'
  have le {C} (x : Definable (off M.ring W) C) := le C (x.mono off_subset) (definable_on x fun _ m => m.2)
  have s := shades_of_solved (N := M.pad c) c d' r le fun u m => ⟨.of_mem m.1, Lies.mono m.2 (by grind)⟩
  have mem {a} (m : a ∈ own M.toMod) : a ∈ (M.pad c).ring := ⟨m.1, Lies.mono m.2 Set.subset_union_left⟩
  have eq {a} (m : a ∈ own M.toMod) (i : a * a = a) : rk (img (up j a) (j Y)) = rk (img (up j a) P) := by
    have r := s.rk_le (h.pad c) (mem m)
    simp only [defect, i, sub_self, add_zero] at r
    exact r.1.antisymm (r.2.trans (rk_mono (img_mono inf_le_left)))
  exact ⟨Y, ⟨(shared_ring M.toMod).avoid M.countable M.spare_countable t y (On.mono o (by grind)),
    fun m => keeps_up.1 ((s.isSub (h.pad c) (by simpa using o)).keeps (mem m))⟩, c, d, o, r,
    by simp only [Kron.tilt, eq M.p_mem M.p_idem, eq M.q_mem M.q_idem], le⟩

end FormsAsCovers.Labels
