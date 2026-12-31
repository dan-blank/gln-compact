import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.StableSubfield

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase
theorem x3_cl {X : Type} (g : Set X → Set X) (hg : ∀ s, s.Finite → (g s).Countable) (c : Set X) (hc : c.Countable) : ∃ M : Set X, M.Countable ∧ c ⊆ M ∧ ∀ s, s.Finite → s ⊆ M → g s ⊆ M := by
  let M : ℕ → Set X := fun n => n.rec c fun _ A => A ∪ ⋃ s ∈ {s | s.Finite ∧ s ⊆ A}, g s
  have m : Monotone M := monotone_nat_of_le_succ fun n => Set.subset_union_left
  refine ⟨⋃ n, M n, Set.countable_iUnion fun n => n.rec hc fun _ h => h.union ((Set.countable_ofPred_finite_subset h).biUnion fun s a => hg s a.1), Set.subset_iUnion M 0, fun s f h => ?_⟩
  obtain ⟨n, hn⟩ := m.directed_le.exists_mem_subset_of_finset_subset_biUnion (s := f.toFinset) (by simpa using h)
  exact Set.subset_iUnion_of_subset (n + 1) (Set.subset_union_of_subset_right (Set.subset_biUnion_of_mem (u := g) (s := {s | s.Finite ∧ s ⊆ M n}) ⟨f, by simpa using hn⟩) _)
theorem x3_sub {N : Type} [Field N] (g : N → Set N) (hg : ∀ z, (g z).Countable) (c : Set N) (hc : c.Countable) :
    ∃ M : Subfield N, (M : Set N).Countable ∧ c ⊆ M ∧ (∀ z ∈ M, g z ⊆ M) ∧ ∀ z, IsAlgebraic M z → z ∈ M := by
  obtain ⟨M, a, b, h⟩ := x3_cl (fun s => algebraicClosure (Subfield.closure s) N ∪ ⋃ z ∈ s, g z) (fun s f => Set.Countable.union (Cardinal.le_aleph0_iff_set_countable.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max (Subfield.closure s) (algebraicClosure (Subfield.closure s) N)).trans (max_le ((Subfield.cardinalMk_closure_le_max s).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.2 f.countable) le_rfl)) le_rfl))) (f.countable.biUnion fun z _ => hg z)) c hc
  have k : ∀ s : Set N, s.Finite → s ⊆ M → ∀ z ∈ Subfield.closure s, z ∈ M := fun s f m z n => h s f m (.inl ((algebraicClosure (Subfield.closure s) N).algebraMap_mem ⟨z, n⟩))
  have k2 : ∀ {x y}, x ∈ M → y ∈ M → ∀ z ∈ Subfield.closure {x, y}, z ∈ M := fun m n => k _ (Set.toFinite _) (Set.pair_subset m n)
  have l : ∀ x y : N, x ∈ Subfield.closure {x, y} := fun x y => Subfield.subset_closure (.inl rfl)
  have r : ∀ x y : N, y ∈ Subfield.closure {x, y} := fun x y => Subfield.subset_closure (.inr rfl)
  refine ⟨{ carrier := M
            mul_mem' := fun m n => k2 m n _ (mul_mem (l _ _) (r _ _))
            one_mem' := k ∅ Set.finite_empty (Set.empty_subset _) _ (one_mem _)
            add_mem' := fun m n => k2 m n _ (add_mem (l _ _) (r _ _))
            zero_mem' := k ∅ Set.finite_empty (Set.empty_subset _) _ (zero_mem _)
            neg_mem' := fun m => k2 m m _ (neg_mem (l _ _))
            inv_mem' := fun _ m => k2 m m _ (inv_mem (l _ _)) }, a, b, fun z m => (Set.subset_union_of_subset_right (by simp) _).trans (h {z} (Set.toFinite _) (Set.singleton_subset_iff.2 m)), ?_⟩
  rintro z ⟨P, n, e⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap (Subfield.closure (Set.range (P.map (algebraMap _ N)).coeff)) N) (P.map (algebraMap _ N))).2
    fun i => ⟨⟨_, Subfield.subset_closure ⟨i, rfl⟩⟩, rfl⟩)
  refine h _ (Polynomial.finite_range_coeff _) (by rintro _ ⟨i, rfl⟩; rw [Polynomial.coeff_map]; exact (P.coeff i).2) (.inl (mem_algebraicClosure_iff.2 ⟨q, ?_, ?_⟩))
  · rintro rfl
    exact Polynomial.map_ne_zero n (hq.symm.trans (Polynomial.map_zero _))
  · rw [← Polynomial.aeval_map_algebraMap N, hq, Polynomial.aeval_map_algebraMap, e]
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
