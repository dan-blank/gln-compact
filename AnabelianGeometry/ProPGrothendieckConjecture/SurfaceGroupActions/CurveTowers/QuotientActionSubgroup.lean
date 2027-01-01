import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open IntermediateField
variable {k κ Ω : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosed κ] [Algebra.IsAlgebraic k κ] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra κ Ω] [IsScalarTower k κ Ω]
  {M : IntermediateField k Ω}
theorem exists_finite_constants_fixed_by_subgroup [Algebra.IsAlgebraic M Ω] (b : algebraicClosure k M = ⊥) (H : Subgroup (Ω ≃ₐ[M] Ω)) (o : IsOpen (H : Set (Ω ≃ₐ[M] Ω))) :
    ∃ k₁ : IntermediateField k κ, FiniteDimensional k k₁ ∧ ∀ y, y ∈ k₁ ↔ ∀ s ∈ H, s (algebraMap κ Ω y) = algebraMap κ Ω y := by
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have : IsGalois k κ := {}
  have := isGalois_of_isAlgClosed_of_charZero M
  let r : (Ω ≃ₐ[M] Ω) →* (κ ≃ₐ[k] κ) := (AlgEquiv.restrictNormalHom κ).comp (.mk' (fun s => s.restrictScalars k) fun _ _ => rfl)
  have e : ∀ s y, algebraMap κ Ω (r s y) = s (algebraMap κ Ω y) := fun s y => AlgEquiv.restrictNormal_commutes (s.restrictScalars k) κ y
  have e' : ∀ s y, r s y = y ↔ s (algebraMap κ Ω y) = algebraMap κ Ω y := fun s y => by rw [← e, (algebraMap κ Ω).injective.eq_iff]
  have c : Continuous r := by
    classical
    refine continuous_of_continuousAt_one r ?_
    rw [ContinuousAt, map_one]
    intro U u
    obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 u
    exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image (algebraMap κ Ω), fun s m => hS _ fun x v => (e' s x).2 (m _ (Finset.mem_image_of_mem _ v))⟩
  have f : ∀ U : Subgroup (Ω ≃ₐ[M] Ω), IsClosed (U : Set (Ω ≃ₐ[M] Ω)) → (fixedField (U.map r)).fixingSubgroup = U.map r := fun U u =>
    InfiniteGalois.fixingSubgroup_fixedField ⟨U.map r, c.isClosedMap _ u⟩
  have g : ∀ (U : Subgroup (Ω ≃ₐ[M] Ω)) y, y ∈ fixedField (U.map r) ↔ ∀ s ∈ U, s (algebraMap κ Ω y) = algebraMap κ Ω y := fun U y => by
    rw [mem_fixedField_iff]
    exact ⟨fun a s m => (e' s y).1 (a _ ⟨s, m, rfl⟩), fun a _ ⟨s, m, z⟩ => z ▸ (e' s y).2 (a s m)⟩
  have t : Function.Surjective r := by
    have z : fixedField (Subgroup.map r ⊤) = ⊥ := bot_unique fun y m => by
      obtain ⟨x, w⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) _).2 fun s => (g ⊤ y).1 m s trivial
      have a : IsAlgebraic k (x : Ω) := (show (x : Ω) = _ from w) ▸ (Algebra.IsAlgebraic.isAlgebraic (R := k) y).algebraMap
      obtain ⟨v, rfl⟩ := b.le (mem_algebraicClosure_iff.2 (isAlgebraic_iff.2 a))
      exact ⟨v, (algebraMap κ Ω).injective ((IsScalarTower.algebraMap_apply k κ Ω v).symm.trans w)⟩
    have := f ⊤ isClosed_univ
    rw [z, fixingSubgroup_bot] at this
    exact fun s => let ⟨x, _, w⟩ := this.le (Subgroup.mem_top s); ⟨x, w⟩
  refine ⟨_, (InfiniteGalois.isOpen_iff_finite _).1 ?_, g H⟩
  rw [f H (H.isClosed_of_isOpen o)]
  exact (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c t)).isOpenMap _ o
theorem exists_curve_fixed_by_open_subgroup {C} (v : Cv M C) (H : Subgroup (Ω ≃ₐ[M] Ω)) (o : IsOpen (H : Set (Ω ≃ₐ[M] Ω))) :
    ∃ k₁ : IntermediateField k κ, FiniteDimensional k k₁ ∧ ∃ (M₁ : IntermediateField k₁ Ω) (i : M →+* M₁), (∀ x, (i x).1 = x) ∧ Cv M₁ ∅ ∧ ∀ s, s ∈ H ↔ ∀ x ∈ M₁, s x = x := by
  obtain ⟨fg, d, b, al, -⟩ := v
  obtain ⟨k₁, fd, m⟩ := exists_finite_constants_fixed_by_subgroup (κ := κ) b H o
  have := isGalois_of_isAlgClosed_of_charZero M
  have ff : (fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩
  have f1 : FiniteDimensional M (fixedField H) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [ff]; exact o)
  let M₁ : IntermediateField k₁ Ω := (fixedField H).toSubfield.toIntermediateField fun y => (mem_fixedField_iff _ _).2 ((m y).1 y.2)
  have a0 : Algebra.IsAlgebraic (fixedField H) Ω := Algebra.IsAlgebraic.tower_top (K := M) _
  have a1 : Algebra.IsAlgebraic M₁ Ω := a0
  refine ⟨k₁, fd, M₁, algebraMap M (fixedField H), fun _ => rfl, ⟨?_, ?_, bot_unique fun x u => ?_, a1, Set.finite_empty⟩, fun s => ?_⟩
  · have : Algebra.EssFiniteType k M := essFiniteType_iff.2 fg
    have : Algebra.EssFiniteType k (fixedField H) := .comp k M _
    have : Algebra.EssFiniteType k M₁ := this
    exact essFiniteType_iff.1 (.of_comp k k₁ M₁)
  · rw [← d, klT, klT, ← trdeg_add_eq k k₁, trdeg_eq_zero (R := k), zero_add]
  · have a : IsAlgebraic κ (x : Ω) := (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).tower_top κ
    obtain ⟨y, w⟩ := (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure κ Ω)).le (mem_algebraicClosure_iff.2 a)
    replace w : algebraMap κ Ω y = x := w
    exact ⟨⟨y, (m y).2 (w ▸ (mem_fixedField_iff _ _).1 x.2)⟩, Subtype.ext w⟩
  · rw [← ff]
    exact mem_fixingSubgroup_iff _ _
section
variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
omit [IsTopologicalGroup Q] in
theorem mem_primeSetResidualKernel_of_map_mem [CompactSpace G] [T2Space Q] (f : G →* Q) (c : Continuous f) (s : Function.Surjective f) {P J J'} (a : f.ker ≤ primeSetResidualKernel P J) (j : J' ⊆ f '' J) {t} (m : f t ∈ primeSetResidualKernel P J') : t ∈ primeSetResidualKernel P J :=
  Subgroup.mem_sInf.2 fun U u => by
    have l : f.ker ≤ U := a.trans (sInf_le u)
    rw [← Subgroup.comap_map_eq_self l]
    exact Subgroup.mem_sInf.1 m (U.map f) ⟨u.1.map f s, (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c s)).isOpenMap _ u.2.1,
      fun q x y => u.2.2.1 q x (y.trans (U.index_map_dvd s)), j.trans (Set.image_mono u.2.2.2)⟩
end
end ProPGrothendieck.TowerLevels₃
