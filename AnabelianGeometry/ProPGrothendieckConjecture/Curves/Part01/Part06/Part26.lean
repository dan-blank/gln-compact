import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.LocalCoordinate
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.TameInertia

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open ProPGrothendieck.SurfaceActionWeightCriterion (level_is_fixed_field_of_subgroup base_level_is_fixed_field place_valuation_lt_one_iff_of_comap_eq₂ level_places_extend_and_restrict valuation_le_uniformizer_of_lt_one place_comap_inclusion_eq exists_openNormalSubgroup_fixes)
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : ProPGrothendieck.BranchedGaloisCover k Q)

omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem k0_tr {D : Derivation k T.KK T.KK} {x : T.KK} (dx : D x ≠ 0) : Transcendental k x := fun h => by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
  simp at dx

omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem k0_pos {x : T.KK} (hx : x ∈ fx k T.af ⊤) (ht : Transcendental k x) : 0 < relfinrank k⟮x⟯ (fx k T.af ⊤) := by
  let A := fx k T.af ⊤
  let x0 : A := ⟨x, hx⟩
  have ht0 : Transcendental k x0 := fun ha => ht (ha.algHom A.val)
  have hf : FiniteDimensional k⟮x0⟯ A := by
    obtain ⟨g, _, _, _, -⟩ := T.curveCondition
    exact (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds k A _ ht0).1
  have hR : relfinrank k⟮x⟯ A = Module.finrank k⟮x0⟯ A := by
    rw [← relfinrank_top_right, ← relfinrank_map_map _ _ A.val, adjoin_map, Set.image_singleton,
      ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  exact hR ▸ Module.finrank_pos

theorem k0_fin {x : T.KK} (hx : x ∈ fx k T.af ⊤) (ht : Transcendental k x) (N : OpenSubgroup Q) (b : k⟮x⟯ ≤ fx k T.af N) :
    FiniteDimensional k⟮x⟯ (extendScalars b) := by
  have a : k⟮x⟯ ≤ fx k T.af ⊤ := adjoin_simple_le_iff.2 hx
  have := (tower_finrank_level_eq_index T _ N.isOpen).1
  refine Module.finite_of_finrank_pos ?_
  rw [← relfinrank_eq_finrank_of_le b, ← relfinrank_mul_relfinrank a (tower_fixedField_top_le T N), relfinrank_eq_finrank_of_le (tower_fixedField_top_le T N)]
  exact mul_pos (k0_pos T hx ht) Module.finrank_pos

theorem k0_lev {x : T.KK} (hx : x ∈ fx k T.af ⊤) (ht : Transcendental k x) (N : OpenSubgroup Q) :
    (∀ u ∈ fx k T.af N, IsAlgebraic k⟮x⟯ u) ∧ ∃ z ∈ fx k T.af N, fx k T.af N ≤ k⟮x, z⟯ := by
  have b := (adjoin_simple_le_iff.2 hx).trans (tower_fixedField_top_le T N)
  have := k0_fin T hx ht N b
  refine ⟨fun u m => (Algebra.IsAlgebraic.isAlgebraic (R := k⟮x⟯) (⟨u, m⟩ : extendScalars b)).algHom (extendScalars b).val, ?_⟩
  obtain ⟨z, hz⟩ := Field.exists_primitive_element k⟮x⟯ (extendScalars b)
  have f : extendScalars b = k⟮x⟯⟮z.1⟯ := by rw [← lift_adjoin_simple, hz, lift_top]
  refine ⟨z, z.2, fun u m => ?_⟩
  rw [← adjoin_simple_adjoin_simple]
  exact f.le m

theorem k0_alg {x : T.KK} (hx : x ∈ fx k T.af ⊤) (ht : Transcendental k x) : Algebra.IsAlgebraic k⟮x⟯ T.KK :=
  ⟨fun w => (k0_lev T hx ht ⟨(MulAction.stabilizer _ w).comap T.af, T.lin.2 w⟩).1 w ((tower_mem_fixedField_iff T _ w).2 fun _ o => o)⟩

theorem fixedField_openSubgroup_isFunctionField [T2Space Q] (N : OpenSubgroup Q) : ∃ n, IsFunctionFieldOfGenus k (fx k T.af N) n := ((towerGaloisCorrespondence_holds k Q T).2.1 _ N.isOpen).1

theorem exists_conj_valuationSubring_of_eq_on_fixedField [T2Space Q] (N : OpenSubgroup Q) (R R' : ValuationSubring T.KK) (h : ∀ z ∈ fx k T.af N, z ∈ R ↔ z ∈ R') : ∃ d ∈ N, ∀ z, T.af d z ∈ R' ↔ z ∈ R := by
  have key : ∀ E F : IntermediateField k T.KK, E ≤ F → IsGalois E T.KK → (∀ z ∈ F, z ∈ R ↔ z ∈ R') →
      ∃ γ : T.KK ≃+* T.KK, (∀ z ∈ F, γ z = z) ∧ ∀ z, γ z ∈ R' ↔ z ∈ R := by
    intro E F hEF hG h
    let _ : Algebra E F := (inclusion hEF).toRingHom.toAlgebra
    have : IsScalarTower E F T.KK := IsScalarTower.of_algebraMap_eq fun x => (IntermediateField.coe_inclusion hEF x).symm
    have : IsGalois F T.KK := IsGalois.tower_top_of_isGalois E _ _
    obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := F) R R' (SetLike.ext fun z : F => h z z.2)
    exact ⟨γ.toRingEquiv, fun z hz => γ.commutes ⟨z, hz⟩, hγ⟩
  obtain ⟨γ, hc, hγ⟩ := key _ _ (tower_fixedField_top_le T N) (tower_isGalois_fixedField_top T) h
  obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 N.toSubgroup N.isClosed γ fun z hz => hc z ((tower_mem_fixedField_iff T _ z).2 hz)
  exact ⟨d, hd, fun z => by rw [e]; exact hγ z⟩

end ProPGrothendieck.CurveTowers.A.P
