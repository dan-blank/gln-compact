import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.UnramifiedQuotientTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.AutomorphismLifting
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.InertiaAtGoodPlace

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Pointwise Classical
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω}
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
theorem exists_conj_eq_on_stabilizer_gauss_point [T2Space Q] [TotallyDisconnectedSpace Q] (yc : GaussPointInertiaCentralises) (ht : Transcendental (Qb p) t) (T : BranchedGaloisCover X.Ω Q) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {x y : T.KK} (f : V[X])
    (e : y ^ 2 = aeval x (f.map V.subtype)) (hf : ¬ IsSquare (f.map (placeValueRingHom v))) (h : X.Ω⟮x, y⟯ = fx X.Ω T.af ⊤) {R} (gs : LiesOverGaussPoint V x R) {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (sV : s • V = V)
    {τ κ} (ov : T.LiesOverWithActionFixing s τ κ ∅) (tx : τ x = x) (ty : τ y = y) : ∃ q, ∀ d, PreservesValuationSubring₃ (T.af d) R → κ d = q * d * q⁻¹ := by
  obtain ⟨s1, s2⟩ := mem_Fx_insert_Cs_iff.1 hs
  have hx : x ∈ fx X.Ω T.af ⊤ := h ▸ subset_adjoin _ _ (by simp)
  refine ((yc _ Q T ⟨x, hx⟩).2 (Qb p) V _ (rs_ev_of_pl v)).2 R s τ κ ((fx X.Ω T.af ⊤).toSubfield ⊓ (τ : T.KK →+* T.KK).eqLocusField (.id _)) gs ov
    (isAlgebraic_of_mem_coordinates T ht h _ ⟨hx, tx⟩ ⟨h.le (subset_adjoin _ _ (by simp)), ty⟩ fun a => ⟨IntermediateField.algebraMap_mem _ _, (ov.1 _).trans (congrArg _ ?_)⟩) (fun z hz => hz) fun z hz => ?_
  · exact adjoin_le_iff.2 (show {t} ⊆ (fixedField (MulAction.stabilizer X.Au t) : Set X.Ω) from Set.singleton_subset_iff.2 fun m => m.2) a.2 ⟨s, s1⟩
  refine openImage_hr_holds X.Ω (Qb p) V _ (rs_ev_of_pl v) _ x y R _ _ s τ gs e (fun i => ?_) hf ov.1 (fun a ha => ?_) tx ty z (h.ge hz)
  · simp only [coeff_map]; exact ⟨(f.coeff i).2, rfl⟩
  · have m := (smul_valuationSubring_eq_iff₂.1 sV a).2 ha
    have := ev_smul_apply_of_fixes_c v s2 ha
    rw [← ev_eq_zero_iff_valuation_lt_one v (sub_mem m ha), place_ev_sub v m ha, ← this, sV, sub_self]
omit [IsTopologicalGroup Q] in
theorem exists_normal_dist_hom_lt {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {κ : E →* MulAut Q} {π : E →* X.Au} (c : Continuous fun x : E × Q => κ x.1 x.2) (op : ∀ z, IsOpen {e | π e z = z})
    (l : ContinuousPadicCharacter p Q) (k : ∀ e ∈ π.ker, ∀ q, l.1 (κ e q) = l.1 q) {ε : ℝ} (hε : 0 < ε) : ∃ W : Subgroup E, W.Normal ∧ (∃ S : Finset X.Ω, ∀ e, π e ∈ X.PointwiseFixingSubgroup S → e ∈ W) ∧
    κ.ker ≤ W ∧ ∀ e ∈ W, ∀ q, dist (l.1 (κ e q)).toAdd (l.1 q).toAdd < ε := by
  let U : Subgroup E :=
    { carrier := {e | ∀ q, dist (l.1 (κ e q)).toAdd (l.1 q).toAdd < ε}
      one_mem' := fun q => by simpa using hε
      mul_mem' := fun {a b} ha hb q => by
        rw [map_mul]; exact (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt (ha _) (hb q))
      inv_mem' := fun {a} ha q => by simpa [dist_comm] using ha (κ a⁻¹ q) }
  have o : IsOpen (U : Set E) := by
    have := l.2
    have := isClosedMap_fst_of_compactSpace _ (isClosed_le (continuous_const (y := ε)) (show Continuous fun x : E × Q => dist (l.1 (κ x.1 x.2)).toAdd (l.1 x.2).toAdd by fun_prop))
    convert this.isOpen_compl
    ext e; simp [U]
  have := U.quotient_finite_of_isOpen o
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have o' := U.normalCore.isOpen_of_isClosed_of_finiteIndex (U.normalCore_isClosed (U.isClosed_of_isOpen o))
  have k : π.ker ≤ U.normalCore := Subgroup.normal_le_normalCore.2 fun e h d => by simpa [k e h] using hε
  refine ⟨U.normalCore, inferInstance, ?_, Subgroup.normal_le_normalCore.2 fun e (h : _ = _) q => by simpa [h] using hε, fun e h => U.normalCore_le h⟩
  obtain ⟨S, hS⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (o'.isClosed_compl.isCompact) (fun z => ((MulAction.stabilizer X.Au z).comap π : Set E)) (fun z => Subgroup.isClosed_of_isOpen _ (op z))
    (Set.eq_empty_of_forall_notMem fun e h => h.1 (k (AlgEquiv.ext (Set.mem_iInter.1 h.2))))
  exact ⟨S, fun e h => by_contra fun n => hS.le ⟨n, Set.mem_iInter₂.2 (mem_Fx_iff_forall_apply_eq.1 h)⟩⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
