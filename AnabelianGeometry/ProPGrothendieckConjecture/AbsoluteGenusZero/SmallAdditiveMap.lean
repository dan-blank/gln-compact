import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField
section
variable {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] {M Y : IntermediateField k F}
omit [CharZero k] [IsAlgClosed F] in
theorem algEquiv_mem_geometricGroup (s : F ≃ₐ[M] F) : s ∈ Ge M := fun ⟨x, m⟩ => by
  obtain ⟨y, w⟩ := (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F)).le (mem_algebraicClosure_iff.2 m)
  subst w
  exact (s.restrictScalars k).commutes y
omit [IsAlgClosed k] in
theorem isGalois_of_isAlgebraic₂ [Algebra.IsAlgebraic M F] : IsGalois M F :=
  have : IsAlgClosure M F := ⟨inferInstance, inferInstance⟩
  {}
theorem compactSpace_geometricGroup₂ [Algebra.IsAlgebraic M F] : CompactSpace (Ge M) := by
  have := isGalois_of_isAlgebraic₂ (M := M)
  refine isCompact_iff_compactSpace.1 ?_
  rw [show ((Ge M : Subgroup _) : Set (F ≃ₐ[M] F)) = Set.univ from Set.eq_univ_of_forall algEquiv_mem_geometricGroup]
  exact isCompact_univ
theorem exists_continuous_inclusion_geometricGroup [Algebra.IsAlgebraic M F] [Algebra.IsAlgebraic Y F] (le : M ≤ Y) : ∃ j : Ge Y →* Ge M, Continuous j ∧ (∀ t x, (j t).1 x = t.1 x) ∧
    ∀ s : Ge M, (∀ x ∈ Y, s.1 x = x) → s ∈ j.range := by
  let r : (F ≃ₐ[Y] F) →* F ≃ₐ[M] F := .mk' (fun g => .ofRingEquiv (f := g.toRingEquiv) fun x => g.commutes ⟨x.1, le x.2⟩) fun _ _ => rfl
  have c : Continuous r := by
    refine continuous_of_continuousAt_one r ?_
    rw [ContinuousAt, map_one]
    intro U u
    obtain ⟨E, fd, e⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 u
    obtain ⟨S, rfl⟩ := (essFiniteType_iff (K := E)).1 inferInstance
    have o : ∀ᶠ s : F ≃ₐ[Y] F in nhds 1, ∀ x ∈ S, s x = x := (Filter.eventually_all_finset S).2 fun x _ =>
      (stabilizer_isOpen_of_isIntegral (K := Y) x).mem_nhds rfl
    refine Filter.mem_map.2 (Filter.mem_of_superset o fun s m => ?_)
    refine e ((mem_fixingSubgroup_iff _ _).2 fun x v => ?_)
    exact (adjoin_le_iff.2 m : _ ≤ (RingHom.eqLocusField (r s).toRingEquiv.toRingHom (.id F)).toIntermediateField (r s).commutes) v
  exact ⟨(r.comp (Ge Y).subtype).codRestrict _ fun g => algEquiv_mem_geometricGroup _, (c.comp continuous_subtype_val).subtype_mk _, fun _ _ => rfl,
    fun s o => ⟨⟨.ofRingEquiv (f := s.1.toRingEquiv) fun x => o x x.2, algEquiv_mem_geometricGroup _⟩, rfl⟩⟩
theorem cv_of_isOpen_fixing {C} (v : Cv M C) (le : M ≤ Y) (o : IsOpen {s : Ge M | ∀ z ∈ Y, s.1 z = z}) : Cv Y ∅ := by
  obtain ⟨fg, d, -, al, -⟩ := v
  have := isGalois_of_isAlgebraic₂ (M := M)
  obtain ⟨N, rfl⟩ : ∃ N : IntermediateField M F, N.restrictScalars k = Y := ⟨extendScalars le, rfl⟩
  have f1 : FiniteDimensional M N := (InfiniteGalois.isOpen_iff_finite _).1 (by
    convert o.preimage (continuous_id.subtype_mk algEquiv_mem_geometricGroup) using 1
    exact Set.ext fun s => mem_fixingSubgroup_iff _ _)
  have a0 : Algebra.IsAlgebraic N F := Algebra.IsAlgebraic.tower_top (K := M) _
  have : Algebra.EssFiniteType k M := essFiniteType_iff.2 fg
  refine ⟨essFiniteType_iff.1 (.comp k M N), ?_, eq_bot_of_isAlgClosed_of_isAlgebraic _, a0, Set.finite_empty⟩
  change Algebra.trdeg k N = 1
  rw [← trdeg_add_eq k M (A := N), trdeg_eq_zero (R := M), add_zero, d]
end
theorem exists_open_normal_subgroup_norm_lt {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {l : G → ℂ_[p]} (c : Continuous l)
    (a : ∀ x y, l (x * y) = l x + l y) {ε : ℝ} (e : 0 < ε) : ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧ (∃ n, U.index = p ^ n) ∧ ∀ x, x ∈ U ↔ ‖l x‖ < ε := by
  let φ : G →* Multiplicative ℂ_[p] := .mk' (fun x => .ofAdd (l x)) a
  let U := (IsUltrametricDist.ball_openAddSubgroup ℂ_[p] e).toAddSubgroup.toSubgroup.comap φ
  have m : ∀ x, x ∈ U ↔ ‖l x‖ < ε := fun x => mem_ball_zero_iff
  have o : IsOpen (U : Set G) := by
    rw [show (U : Set G) = {x | ‖l x‖ < ε} from Set.ext m]
    exact isOpen_lt c.norm continuous_const
  have := U.quotient_finite_of_isOpen o
  refine ⟨U, inferInstance, o, IsPGroup.iff_card.1 (show IsPGroup p (G ⧸ U) from fun q => ?_), m⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have t : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have u := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one t).mul_const (l x)).norm
  rw [zero_mul, norm_zero] at u
  obtain ⟨n, w⟩ := (u.eventually (gt_mem_nhds e)).exists
  refine ⟨n, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, m]
  have := congrArg Multiplicative.toAdd (map_pow φ x (p ^ n))
  rw [toAdd_pow, nsmul_eq_mul, Nat.cast_pow] at this
  exact (show l _ = _ from this) ▸ w
theorem eq_zero_of_forall_norm_lt {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} (h : ∀ ε > 0, ‖x‖ < ε) : x = 0 := by_contra fun n => lt_irrefl _ (h _ (norm_pos_iff.2 n))
end ProPGrothendieck.AbsoluteGenusZero
