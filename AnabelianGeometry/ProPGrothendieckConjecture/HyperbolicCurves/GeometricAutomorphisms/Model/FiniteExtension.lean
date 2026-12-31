import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.LinearMapsModInner
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain
import AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite
import AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
section
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
theorem exists_finite_separating_place (f : L.FG) (d : Algebra.trdeg K L = 1) (c : ValuationSubring L) : ∃ B : Finset L, ∀ V W : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → IsPlaceTrivialOnConstants K W → W.comap (algebraMap L Ω) = c →
    (∀ x ∈ B, x.1 ∈ V ↔ x.1 ∈ W) → V.comap (algebraMap L Ω) = c := by
  classical
  by_cases h : ∃ W : ValuationSubring Ω, IsPlaceTrivialOnConstants K W ∧ W.comap (algebraMap L Ω) = c
  swap
  · exact ⟨∅, fun _ W _ a b => (h ⟨W, a, b⟩).elim⟩
  obtain ⟨U, u, e⟩ := h
  obtain ⟨x, hx⟩ : ∃ x : L, x.1 ∉ U := by_contra fun n => u.1 (valuationSubring_eq_top_of_isAlgebraic (A := L) U fun a => by_contra fun o => n ⟨a, o⟩)
  have n : Transcendental K x.1⁻¹ := fun a => hx (u.2 _ (IsAlgebraic.inv_iff.1 a))
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem ((klT (L := L)).symm.trans d) _ (mem_adjoin_simple_self K _) n).2
  have g := existsUnique_place_at_natCast n rfl (u := AdjoinSimple.gen K x.1⁻¹) rfl 0
  have T := klF (adjoin_simple_le_iff.2 (inv_mem x.2)) f (Set.Subsingleton.finite (fun _ a _ b => g.unique a b))
  have : ∀ b : ValuationSubring L, ∃ y : L, (y ∈ b ↔ y ∈ c) → b = c := fun b => by_contra fun o =>
    o ⟨0, fun _ => ValuationSubring.ext _ _ fun y => by_contra fun k => o ⟨y, fun l => (k l).elim⟩⟩
  choose y hy using this
  refine ⟨insert x (T.toFinset.image y), fun V W v _ a b => hy _ ((b _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y ((T.mem_toFinset (a := V.comap (algebraMap L Ω))).2 ⟨fun z => v.2 _ (isAlgebraic_algebraMap z), fun o => hx ?_⟩)))).trans (by rw [← a]; rfl))⟩
  have k : x.1 ∈ V := by
    rw [Nat.cast_zero, sub_zero] at o
    exact inv_inv x.1 ▸ o
  exact (show x ∈ U.comap (algebraMap L Ω) from e.symm ▸ a ▸ (b x (Finset.mem_insert_self _ _)).1 k)
theorem exists_finite_detecting_comap_mem (f : L.FG) (d : Algebra.trdeg K L = 1) {C : Set (ValuationSubring L)} (c : C.Finite) : ∃ B : Finset Ω, adjoin K (B : Set Ω) = L ∧
    ∀ V W : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → IsPlaceTrivialOnConstants K W → W.comap (algebraMap L Ω) ∈ C → (∀ x ∈ B, x ∈ V ↔ x ∈ W) → V.comap (algebraMap L Ω) ∈ C := by
  classical
  choose B hB using exists_finite_separating_place f d
  obtain ⟨A, hA⟩ := f
  refine ⟨A ∪ (c.toFinset.biUnion B).image Subtype.val, le_antisymm (adjoin_le_iff.2 fun x m => ?_) (hA.ge.trans (adjoin.mono _ _ _ (Finset.coe_subset.2 Finset.subset_union_left))), fun V W v w a b => ?_⟩
  · rcases Finset.mem_union.1 m with m | m
    · exact hA.le (subset_adjoin _ _ m)
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 m
      exact y.2
  · rwa [hB _ V W v w rfl fun x m => b _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨_, c.mem_toFinset.2 a, m⟩)))]
theorem exists_model_over_finite_extension (k : Type) [Field k] [Algebra k K] [Algebra.IsAlgebraic k K] [Algebra k Ω] [IsScalarTower k K Ω] (f : L.FG) (d : Algebra.trdeg K L = 1) {C : Set (ValuationSubring L)} (c : C.Finite) :
    ∃ (A : IntermediateField k Ω) (M : IntermediateField A Ω) (D : _), Module.Finite k A ∧ Cv M D ∧ adjoin K (M : Set Ω) = L ∧
      ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap M Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C) := by
  obtain ⟨B, hB, hC⟩ := exists_finite_detecting_comap_mem f d c
  obtain ⟨A, le, al, a⟩ : ∃ A ≤ adjoin k (B : Set Ω), Algebra.IsAlgebraic k A ∧ ∀ x ∈ adjoin k (B : Set Ω), IsAlgebraic k x → x ∈ A := ⟨adjoin k (B : Set Ω) ⊓ algebraicClosure k Ω, inf_le_left,
    ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩, fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
  obtain ⟨M, m⟩ : ∃ M : IntermediateField A Ω, M.restrictScalars k = adjoin k (B : Set Ω) := ⟨extendScalars le, rfl⟩
  have bm : ∀ x ∈ B, x ∈ M := fun x o => m.ge (subset_adjoin _ _ o)
  have ml : ∀ x ∈ M, x ∈ L := fun x o => (m.le.trans (adjoin_le_iff.2 fun y o => hB.le (subset_adjoin _ _ o) : _ ≤ L.restrictScalars k)) o
  have : Algebra.EssFiniteType k M := essFiniteType_iff.2 (show (M.restrictScalars k).FG from ⟨B, m.symm⟩)
  obtain ⟨x, xb, ht⟩ : ∃ x ∈ B, Transcendental K x := by
    by_contra! hn
    have : Algebra.IsAlgebraic K L := hB ▸ isAlgebraic_adjoin fun y o => (not_not.1 (hn y o) : IsAlgebraic _ _).isIntegral
    exact zero_ne_one (trdeg_eq_zero.symm.trans d)
  have t1 : Algebra.trdeg A Ω = 1 := by
    have e1 := trdeg_add_eq k A (A := Ω)
    have e2 := trdeg_add_eq k K (A := Ω)
    rw [trdeg_eq_zero (R := k), zero_add] at e1 e2
    rw [e1, ← e2, ← klT (L := L), d]
  obtain ⟨t2, t3⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem t1 M (bm x xb) fun o => ht ((o.restrictScalars k).tower_top K)
  let i : M →+* L := (algebraMap M Ω).codRestrict L fun x => ml x x.2
  refine ⟨A, M, (·.comap i) '' {b ∈ C | ∃ W : ValuationSubring Ω, IsPlaceTrivialOnConstants K W ∧ W.comap (algebraMap L Ω) = b}, finite_of_isAlgebraic_of_essFiniteType k A M, ⟨essFiniteType_iff.1 (.of_comp k A M), t2,
    bot_unique fun x u => ⟨⟨x, a _ (m.le x.2) ((isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).restrictScalars k)⟩, rfl⟩, t3, (c.subset fun _ o => o.1).image _⟩,
    le_antisymm (adjoin_le_iff.2 ml) (hB.ge.trans (adjoin.mono _ _ _ bm)), fun V v => ⟨?_, fun o => ⟨_, ⟨o, V, v, rfl⟩, rfl⟩⟩⟩
  rintro ⟨_, ⟨o, W, w, rfl⟩, e⟩
  exact hC V W v w o fun x b => (SetLike.ext_iff.1 e ⟨x, bm x b⟩).symm
end
end ProPGrothendieck.HyperbolicCurves
