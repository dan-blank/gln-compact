import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.SeparatingCharacter

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)

theorem cyclotomic_eq_of_algEquiv_apply_eq (p : ℕ) [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (k : IntermediateField K Ω) (s : Ω ≃ₐ[k] Ω) (t : Ω ≃ₐ[K] Ω)
    (h : ∀ y, s y = t y) : cy p k Ω s = cy p K Ω t :=
  congrArg (cyclotomicCharacter Ω p) (RingEquiv.ext h)

theorem sq_gal {K Ω R : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [Group R] [TopologicalSpace R] [IsTopologicalGroup R] (f : R →* (Ω ≃ₐ[K] Ω))
    (c : Continuous f) (o : IsOpen (f.range : Set (Ω ≃ₐ[K] Ω))) :
    ∃ (k : IntermediateField K Ω) (φ : R →* (Ω ≃ₐ[k] Ω)), FiniteDimensional K k ∧ Continuous φ ∧ Surjective φ ∧ ∀ e y, φ e y = f e y := by
  let H : ClosedSubgroup (Ω ≃ₐ[K] Ω) := ⟨f.range, Subgroup.isClosed_of_isOpen _ o⟩
  let k := IntermediateField.fixedField f.range
  have hk : k.fixingSubgroup = f.range := InfiniteGalois.fixingSubgroup_fixedField H
  have fd : FiniteDimensional K k := (InfiniteGalois.isOpen_iff_finite k).1 (by rw [hk]; exact o)
  let φ : R →* (Ω ≃ₐ[k] Ω) := (IntermediateField.fixingSubgroupEquiv k).toMonoidHom.comp (f.codRestrict k.fixingSubgroup fun e => hk ▸ ⟨e, rfl⟩)
  have a : ∀ e y, φ e y = f e y := fun _ _ => rfl
  refine ⟨k, φ, fd, ?_, fun s => ?_, a⟩
  · refine continuous_of_continuousAt_one φ ?_
    rw [ContinuousAt, map_one]
    intro s hs
    obtain ⟨F, hF, le⟩ := (krullTopology_mem_nhds_one_iff _ _ s).1 hs
    have : FiniteDimensional K (F.restrictScalars K) := FiniteDimensional.trans K k F
    have op := (F.restrictScalars K).fixingSubgroup_isOpen
    refine mem_map.2 (mem_of_superset ((op.preimage c).mem_nhds ?_) fun e he => le ?_)
    · simp only [Set.mem_preimage, map_one]
      exact one_mem _
    · exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => (a e x).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 he x hx)
  · obtain ⟨e, he⟩ : ((IntermediateField.fixingSubgroupEquiv k).symm s).1 ∈ f.range := hk ▸ ((IntermediateField.fixingSubgroupEquiv k).symm s).2
    exact ⟨e, AlgEquiv.ext fun y => by rw [a, he]; rfl⟩

theorem sq_ext {P E D : Type} [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group D] [TopologicalSpace D] [Pf D]
    (j : P →ₜ* E) (inj : Injective j) (O : Subgroup P) (r : O →* D) (hO : IsOpen (O : Set P)) (hr : Continuous r) (hs : Surjective r)
    (V : Subgroup E) [V.Normal] (hV : IsOpen (V : Set E)) (h1 : ∀ q, j q ∈ V → q ∈ O)
    (h2 : ∀ v ∈ V, ∀ u : O, ∃ w : O, j w = v * j u * v⁻¹ ∧ (r u = 1 → r w = 1)) :
    ∃ (R : OpenSubgroup E) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (m : R →ₜ* E') (j' : D →ₜ* E'), Surjective m ∧ Injective j' ∧
      (∀ q, j q ∈ R ↔ q ∈ O) ∧ (∀ e : R, ∃ (o : O) (v : E), v ∈ V ∧ e.1 = j o * v) ∧ (∀ v ∈ V, v ∈ R) ∧
      (∀ (u : O) (e : R), e.1 = j u → m e = j' (r u)) ∧ ∀ e : R, m e = 1 → ∃ u : O, e.1 = j u := by
  let R : OpenSubgroup E := ⟨O.map j.toMonoidHom ⊔ V, Subgroup.isOpen_mono le_sup_right hV⟩
  have mR : ∀ e, e ∈ R ↔ ∃ (o : O) (v : E), v ∈ V ∧ e = j o * v := fun e => by
    refine (Subgroup.mem_sup_of_normal_right (s := O.map j.toMonoidHom) (t := V)).trans ⟨?_, ?_⟩
    · rintro ⟨_, ⟨o, ho, rfl⟩, v, hv, rfl⟩
      exact ⟨⟨o, ho⟩, v, hv, rfl⟩
    · rintro ⟨o, v, hv, rfl⟩
      exact ⟨_, ⟨o, o.2, rfl⟩, v, hv, rfl⟩
  have jR : ∀ u : O, j u ∈ R := fun u => (mR _).2 ⟨u, 1, one_mem _, (mul_one _).symm⟩
  have RO : ∀ q, j q ∈ R ↔ q ∈ O := fun q => by
    refine ⟨fun h => ?_, fun h => jR ⟨q, h⟩⟩
    obtain ⟨o, v, hv, e⟩ := (mR _).1 h
    have : o.1⁻¹ * q ∈ O := h1 _ (by rw [map_mul, map_inv, e, inv_mul_cancel_left]; exact hv)
    simpa using O.mul_mem o.2 this
  have : Pf R := profinite_openSubgroup R
  have : CompactSpace O := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hO).isCompact
  let N : Subgroup R := ((r.ker.map O.subtype).map j.toMonoidHom).comap (SubgroupClass.subtype R)
  have mN : ∀ e : R, e ∈ N ↔ ∃ u : O, r u = 1 ∧ j u = e.1 := fun e => by
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      exact ⟨u, hu, h⟩
    · rintro ⟨u, hu, h⟩
      exact ⟨_, ⟨u, hu, rfl⟩, h⟩
  have Nn : N.Normal := ⟨fun x hx e => by
    obtain ⟨u, hu, h⟩ := (mN x).1 hx
    obtain ⟨o, v, hv, he⟩ := (mR _).1 e.2
    obtain ⟨w, hw, hw'⟩ := h2 v hv u
    refine (mN _).2 ⟨o * w * o⁻¹, by simp [hw' hu], ?_⟩
    change j (o.1 * w.1 * o.1⁻¹) = e.1 * x.1 * e.1⁻¹
    rw [map_mul, map_mul, map_inv, hw, h, he]
    group⟩
  have Nc : IsClosed (N : Set R) := by
    have k : IsClosed (r.ker : Set O) := isClosed_singleton.preimage hr
    have := (k.isCompact.image (j.continuous.comp continuous_subtype_val)).isClosed.preimage (continuous_subtype_val (p := fun x => x ∈ R))
    convert this using 1
    ext e
    exact (mN e).trans ⟨fun ⟨u, a, b⟩ => ⟨u, a, b⟩, fun ⟨u, a, b⟩ => ⟨u, a, b⟩⟩
  obtain ⟨E', _, _, _, m, ms, mk⟩ := exists_profinite_quotient_ker_eq N Nn Nc
  have m1 : ∀ e : R, m e = 1 ↔ e ∈ N := fun e => by rw [← mk]; rfl
  let ι : O →* R := (j.toMonoidHom.comp O.subtype).codRestrict R jR
  have cι : Continuous ι := (j.continuous.comp continuous_subtype_val).subtype_mk _
  let j₀ : D →* E' := r.liftOfSurjective hs ⟨m.toMonoidHom.comp ι, fun u hu => (m1 _).2 ((mN _).2 ⟨u, hu, rfl⟩)⟩
  have a : ∀ u, j₀ (r u) = m (ι u) := fun u => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u
  have q : IsQuotientMap r := hr.isClosedMap.isQuotientMap hr hs
  have cj : Continuous j₀ := q.continuous_iff.2 ((m.continuous.comp cι).congr fun u => (a u).symm)
  refine ⟨R, E', _, _, ‹_›, m, ⟨j₀, cj⟩, ms, (injective_iff_map_eq_one j₀).2 fun d hd => ?_, RO, fun e => (mR _).1 e.2, fun v hv => (mR _).2 ⟨1, v, hv, by simp⟩,
    fun u e h => ?_, fun e h => ?_⟩
  · obtain ⟨u, rfl⟩ := hs d
    obtain ⟨w, hw, e⟩ := (mN _).1 ((m1 _).1 ((a u).symm.trans hd))
    rwa [← Subtype.ext (inj e)]
  · obtain rfl : e = ι u := Subtype.ext h
    exact (a u).symm
  · obtain ⟨u, -, e⟩ := (mN _).1 ((m1 _).1 h)
    exact ⟨u, e.symm⟩

end ProPGrothendieck.MotivicMarkedExtensions
