import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
theorem valuation_comap_isEquiv {L L' : Type} [Field L] [Field L'] (f : L →+* L') (R : ValuationSubring L') : (R.comap f).valuation.IsEquiv (R.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.2 fun {x} => by simp [ValuationSubring.valuation_le_one_iff]
theorem eo_map_algEquiv {k L L' : Type} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] (μ : L ≃ₐ[k] L') {x : L} {B : Finset k} (h : IsUnramifiedOutside₄ x B) : IsUnramifiedOutside₄ (μ x) B := by
  refine ⟨fun a => h.1 ((isAlgebraic_algHom_iff μ.toAlgHom μ.injective).1 a), fun P a ha h1 z h2 => ?_⟩
  obtain ⟨z, rfl⟩ := μ.surjective z
  have e := valuation_comap_isEquiv (μ : L →+* L') P.1
  have := h.2 ⟨P.1.comap (μ : L →+* L'), fun c => by simpa using P.2.1 c, fun t => P.2.2 (eq_top_iff.2 fun w _ => by
    simpa using (t ▸ trivial : μ.symm w ∈ P.1.comap (μ : L →+* L')))⟩ a ha (e.lt_one_iff_lt_one.2 (by simpa using h1)) z (e.lt_one_iff_lt_one.2 h2)
  simpa using e.le_iff_le.1 this
variable {p : ℕ} [Fact p.Prime]
variable {Y : ClosedProPSurfaceGroup p} {X : ClosedCurveField p} {t : X.Ω}
theorem isAlgebraic_tower_of_mem_subfield (ht : Transcendental (Qb p) t) (T : BranchedGaloisCover X.Ω Y.Q) {x y : T.KK} {f : X.Ω[X]} (e : y ^ 2 = aeval x f) (h : X.Ω⟮x, y⟯ = fx X.Ω T.af ⊤) (F : Subfield T.KK) (hx : x ∈ F)
    (hF : ∀ a : ℚ_[p]⟮t⟯, algebraMap X.Ω T.KK a ∈ F) : Algebra.IsAlgebraic F T.KK := by
  have := isAlgebraic_adjoin_simple_of_transcendental ht
  have := tower_isGalois_fixedField_top T
  let A := algebraicClosure F T.KK
  have a1 : ∀ a, algebraMap X.Ω T.KK a ∈ A := fun a => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]⟮t⟯) a).ringHom_of_comp_eq
    (((algebraMap X.Ω T.KK).comp (algebraMap ℚ_[p]⟮t⟯ X.Ω)).codRestrict F hF) _ (RingHom.injective _) rfl)
  have a2 : x ∈ A := A.algebraMap_mem ⟨x, hx⟩
  have a3 : y ∈ A := mem_algebraicClosure_iff.2 (.of_pow two_pos (mem_algebraicClosure_iff.1 (by
    rw [e, aeval_eq_sum_range]; exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (a1 _) (pow_mem a2 _))))
  have a4 : ∀ z : fx X.Ω T.af ⊤, algebraMap _ T.KK z ∈ A := fun z =>
    (show fx X.Ω T.af ⊤ ≤ A.toSubfield.toIntermediateField a1 from h.ge.trans (adjoin_le_iff.2 (Set.pair_subset a2 a3))) z.2
  exact ⟨fun z => ((Algebra.IsAlgebraic.isAlgebraic (R := fx X.Ω T.af ⊤) z).ringHom_of_comp_eq ((algebraMap _ T.KK).codRestrict A a4) (RingHom.id _) (RingHom.injective _) rfl).restrictScalars F⟩
theorem rs_ev_of_pl {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) : NodalCurveReduction.IsResidueMap₂ V (X.ev V) :=
  ⟨fun _ a _ b => place_ev_add v a b, fun _ a _ b => place_ev_mul v a b, fun _ a => ev_eq_zero_iff_valuation_lt_one v a, fun y => ⟨_, c_mem_valuationSubring v y, placeValue_const v y⟩⟩
theorem inertia_acts_inner_on_gaussPoint_group (ce : InertiaCentralisesGaussGroup) (hr : DoubleCoverResidueField) (ht : Transcendental (Qb p) t) (T : BranchedGaloisCover X.Ω Y.Q) (auxiliaryFullCondition : T.IsFreeOnPlacesWithGenus Y.g) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {x y : T.KK} (f : V[X])
    (e : y ^ 2 = aeval x (f.map V.subtype)) (hf : ¬ IsSquare (f.map (placeValueRingHom v))) (h : X.Ω⟮x, y⟯ = fx X.Ω T.af ⊤) {R} (gs : LiesOverGaussPoint V x R) {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (sV : s • V = V)
    {τ κ} (ov : T.LiesOverWithActionFixing s τ κ ∅) (tx : τ x = x) (ty : τ y = y) : ∃ q, ∀ d, PreservesValuationSubring₃ (T.af d) R → κ d = q * d * q⁻¹ := by
  obtain ⟨s1, s2⟩ := mem_Fx_insert_Cs_iff.1 hs
  have hx : x ∈ fx X.Ω T.af ⊤ := h ▸ subset_adjoin _ _ (by simp)
  refine ce p Y _ T auxiliaryFullCondition (Qb p) V _ x (rs_ev_of_pl v) hx R s τ κ ((fx X.Ω T.af ⊤).toSubfield ⊓ (τ : T.KK →+* T.KK).eqLocusField (.id _)) gs ov
    (isAlgebraic_tower_of_mem_subfield ht T e h _ ⟨hx, tx⟩ fun a => ⟨IntermediateField.algebraMap_mem _ _, (ov.1 _).trans (congrArg _ ?_)⟩) (fun z hz => hz) ?_
  · exact adjoin_le_iff.2 (show {t} ⊆ (fixedField (MulAction.stabilizer X.Au t) : Set X.Ω) from Set.singleton_subset_iff.2 fun m => m.2) a.2 ⟨s, s1⟩
  · rw [← h]
    refine hr X.Ω (Qb p) V _ (rs_ev_of_pl v) _ x y R _ _ s τ gs e (fun i => ?_) hf ov.1 (fun a ha => ?_) tx ty
    · simp only [coeff_map]; exact ⟨(f.coeff i).2, rfl⟩
    · have m := (smul_valuationSubring_eq_iff₂.1 sV a).2 ha
      have := ev_smul_apply_of_fixes_c v s2 ha
      rw [← ev_eq_zero_iff_valuation_lt_one v (sub_mem m ha), place_ev_sub v m ha, ← this, sV, sub_self]
theorem kappa_j_apply_conj (Z : Ac Y) (q d : Y.Q) : Z.κ (Z.j q) d = q * d * q⁻¹ := Z.con.2.1 (by simp [(Z.inn _ _).1])
theorem exists_normal_dist_character_lt (Z : Ac Y) {π : Z.E →* X.Au} {T Φ} (ta : Z.ActsOnTowerOverBase π T Φ) (l : Y.ContinuousPadicHom) {ε : ℝ} (hε : 0 < ε) : ∃ W : Subgroup Z.E, W.Normal ∧ (∃ S : Finset X.Ω, ∀ e, π e ∈ X.PointwiseFixingSubgroup S → e ∈ W) ∧
    Z.κ.ker ≤ W ∧ ∀ e ∈ W, ∀ q, dist (l.1 (Z.κ e q)).toAdd (l.1 q).toAdd < ε := by
  let U : Subgroup Z.E :=
    { carrier := {e | ∀ q, dist (l.1 (Z.κ e q)).toAdd (l.1 q).toAdd < ε}
      one_mem' := fun q => by simpa using hε
      mul_mem' := fun {a b} ha hb q => by
        rw [map_mul]; exact (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt (ha _) (hb q))
      inv_mem' := fun {a} ha q => by simpa [dist_comm] using ha (Z.κ a⁻¹ q) }
  have c : Continuous fun x : Z.E × Y.Q => Z.κ x.1 x.2 := (Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff.2 (by
    have := Z.con.1
    simp only [Function.comp_def, fun a b => (Z.inn a b).1]; fun_prop)
  have o : IsOpen (U : Set Z.E) := by
    have := l.2
    have := isClosedMap_fst_of_compactSpace _ (isClosed_le (continuous_const (y := ε)) (show Continuous fun x : Z.E × Y.Q => dist (l.1 (Z.κ x.1 x.2)).toAdd (l.1 x.2).toAdd by fun_prop))
    convert this.isOpen_compl
    ext e; simp [U]
  have := U.quotient_finite_of_isOpen o
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have o' := U.normalCore.isOpen_of_isClosed_of_finiteIndex (U.normalCore_isClosed (U.isClosed_of_isOpen o))
  have k : π.ker ≤ U.normalCore := Subgroup.normal_le_normalCore.2 (ta.2.2.2.2.1 ▸ fun _ ⟨q, h⟩ d => by simpa [← h, kappa_j_apply_conj] using hε)
  refine ⟨U.normalCore, inferInstance, ?_, Subgroup.normal_le_normalCore.2 fun e (h : _ = _) q => by simpa [h] using hε, fun e h => U.normalCore_le h⟩
  obtain ⟨S, hS⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (o'.isClosed_compl.isCompact) (fun z => ((MulAction.stabilizer X.Au z).comap π : Set Z.E)) (fun z => Subgroup.isClosed_of_isOpen _ (by
    convert ta.2.2.2.1 (algebraMap _ _ z)
    ext e; simp [(ta.2.1 e).1])) (Set.eq_empty_of_forall_notMem fun e h => h.1 (k (AlgEquiv.ext (Set.mem_iInter.1 h.2))))
  exact ⟨S, fun e h => by_contra fun n => hS.le ⟨n, Set.mem_iInter₂.2 (mem_Fx_iff_forall_apply_eq.1 h)⟩⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
