import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.BoundedMonicPolynomials
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.TameInertia
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.ValuationRings
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.OpenSubgroupField
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SemilinearExtension

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Polynomial
open ProPGrothendieck.MarkedExtensions₂ (IsFrobeniusOffSet)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap gaussPoints_holds gaussPoint_valuation_algebraMap_lt_one_iff)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint)
theorem rc_min {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A : ValuationSubring Ω) {y : Ω} (j : IsIntegral K y) (u : ∀ a ∈ (minpoly K y).coeffs, algebraMap K Ω a ∈ A) : y ∈ A := by
  obtain ⟨f, a, -, b⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap A Ω) ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, show algebraMap K Ω ((minpoly K y).coeff n) ∈ A by
    by_cases z : (minpoly K y).coeff n = 0
    exacts [by simp [z], u _ (coeff_mem_coeffs z)]⟩, (coeff_map _ _).symm⟩) ((minpoly.monic j).map (algebraMap K Ω))
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral A y from ⟨f, b, by rw [eval₂_eq_eval_map, a, eval_map_algebraMap, minpoly.aeval]⟩)
  exact w.2
theorem rc_mu {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {y : Ω} (h : y = 0 ∨ IsOfFinOrder y) : y ∈ A := by
  rcases h with rfl | h
  · exact zero_mem _
  obtain ⟨n, a, b⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact (A.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le a.ne').1 (by rw [← map_pow, b, map_one])).le
theorem rc_fin {k K : Type} [Field k] [Finite k] [Field K] (f : k →+* K) (a : k) : f a = 0 ∨ IsOfFinOrder (f a) := by
  by_cases h : a = 0
  · simp [h]
  exact .inr (f.toMonoidHom.isOfFinOrder ((Units.coeHom k).isOfFinOrder (isOfFinOrder_of_finite (Units.mk0 a h))))
theorem finite_valuationSubring_mem_not_mem {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K] {t : K} (ht : Transcendental k t) (h : k⟮t⟯ = ⊤) (a : K) : {V : ValuationSubring K | t ∈ V ∧ a ∉ V}.Finite := by
  let _ := (aeval (R := k) t).toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective k[X] K).2 (transcendental_iff_injective.1 ht)
  have := IsFractionRing.of_field k[X] K fun z => (mem_adjoin_simple_iff _ z).1 (h.ge trivial)
  refine ((IsDedekindDomain.HeightOneSpectrum.Support.finite k[X] a).image fun x => (x.valuation K).valuationSubring).subset fun V ⟨u, v⟩ => ?_
  obtain ⟨x, rfl⟩ := MarkedExtensions₂.exists_eq_valuationSubring_heightOneSpectrum (B := k[X]) V (fun e => v (e.ge trivial)) fun f => show aeval t f ∈ V from aeval_eq_sum_range (p := f) t ▸ sum_mem fun i _ => by
    rw [Algebra.smul_def]; exact mul_mem (rc_mu V (rc_fin _ _)) (pow_mem u i)
  exact ⟨x, show 1 < x.valuation K a from not_le.1 v, rfl⟩
theorem isTranscendenceBasis_single_of_isAlgebraic {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} (ht : Transcendental k t) (h : Algebra.IsAlgebraic k⟮t⟯ Ω) : IsTranscendenceBasis k ![t] :=
  (show AlgebraicIndependent k ![t] from algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 (by rwa [Matrix.range_cons_empty]))
theorem rc_eq {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {S : Set Ω} (g : Ω →+* Ω) (a : ∀ c, g (algebraMap k Ω c) = algebraMap k Ω c) (b : ∀ y ∈ S, g y = y) : ∀ y ∈ adjoin k S, g y = y :=
  fun _ m => (adjoin_le_iff (T := (g.eqLocusField (.id Ω)).toIntermediateField a).2 b) m
theorem isIntegral_subring_of_monic_coeff_mem {Ω : Type} [Field Ω] (C : Subring Ω) {y : Ω} {g : Polynomial Ω} (m : g.Monic) (e : g.eval y = 0) (u : ∀ n, g.coeff n ∈ C) : IsIntegral C y := by
  obtain ⟨f, a, -, b⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap C Ω) ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, u n⟩, rfl⟩) m
  exact ⟨f, b, by rw [eval₂_eq_eval_map, a, e]⟩
theorem exists_pow_algEquiv_fixes_finset₂ {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] (s : Ω ≃ₐ[F] Ω) (S : Finset Ω) : ∃ n, 0 < n ∧ ∀ z ∈ S, (s ^ n) z = z := by
  have o : IsOpen ((⨅ z : S, MulAction.stabilizer (Ω ≃ₐ[F] Ω) z.1 : Subgroup _) : Set (Ω ≃ₐ[F] Ω)) :=
    (congrArg IsOpen Subgroup.coe_iInf).mpr (isOpen_iInter_of_finite fun z => stabilizer_isOpen_of_isIntegral _)
  have := Subgroup.quotient_finite_of_isOpen _ o
  obtain ⟨n, a, -, b⟩ := (⨅ z : S, MulAction.stabilizer (Ω ≃ₐ[F] Ω) z.1).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite s
  exact ⟨n, a, fun z m => Subgroup.mem_iInf.1 b ⟨z, m⟩⟩
theorem rc_red {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {R : ValuationSubring Ω} (π : R →+* Ω₀) (hs : Function.Surjective π) (hk : ∀ y, π y = 0 ↔ R.valuation y < 1) (s : RingAut Ω) (h : SurfaceActionWeightCriterion.PreservesValuationSubring₃ s R) :
    ∃ φ : RingAut Ω₀, ∀ y z : R, z = s y → π z = φ (π y) := by
  let s' : R →+* R := ((s : Ω →+* Ω).comp R.subtype).codRestrict R fun y => (h y).2 y.2
  obtain ⟨f, e⟩ : ∃ f : Ω₀ →+* Ω₀, ∀ y, f (π y) = π (s' y) := ⟨_, π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) ⟨π.comp s', fun y m => (hk _).2 ((SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_kp h).2 ((hk y).1 m))⟩⟩
  refine ⟨.ofBijective f ⟨f.injective, hs.forall.2 fun y => ⟨π ⟨s.symm y, (h _).1 (by simp)⟩, (e _).trans (congrArg π (Subtype.ext (s.apply_symm_apply y)))⟩⟩, fun y z u => ?_⟩
  exact (congrArg π (Subtype.ext u)).trans (e y).symm
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {x : Ω}
theorem rc_int {w : Ω} (h : IsAlgebraic k⟮x⟯ w) : ∃ u ∈ k⟮x⟯, u ≠ 0 ∧ ∃ c : Finset k, ∀ O : ValuationSubring k, (c : Set k) ⊆ O → IsIntegral (Subring.closure (insert x (algebraMap k Ω '' O))) (u * w) := by
  classical
  obtain ⟨y, y0, g, m, e⟩ := (isAlgebraic_adjoin_iff.1 h).exists_integral_multiple
  choose f hf using fun n => (Algebra.adjoin_singleton_eq_range_aeval k x).le (g.coeff n).2
  refine ⟨y, algebra_adjoin_le_adjoin _ _ y.2, fun o => y0 (Subtype.ext o), g.support.biUnion fun n => (f n).coeffs, fun O s => isIntegral_subring_of_monic_coeff_mem _ (m.map (algebraMap _ Ω)) (by rw [eval_map]; exact e) fun n => ?_⟩
  by_cases z : g.coeff n = 0
  · simp [z]
  rw [coeff_map, show algebraMap _ Ω (g.coeff n) = aeval x (f n) from (hf n).symm, aeval_def, eval₂_eq_sum]
  exact sum_mem fun i o => mul_mem (Subring.subset_closure (.inr ⟨_, s (Finset.mem_biUnion.2 ⟨n, mem_support_iff.2 z, coeff_mem_coeffs (mem_support_iff.1 o)⟩), rfl⟩))
    (pow_mem (Subring.subset_closure (.inl rfl)) _)
variable [IsAlgClosed k]
theorem rc_l1 {w : Ω} (h : IsAlgebraic k⟮x⟯ w) : ∃ c : Finset k, ∀ W : ValuationSubring Ω, x ∈ W → (∀ a ∈ c, algebraMap k Ω a ∈ W ∧ W.valuation (x - algebraMap k Ω a) = 1) → w ∈ W := by
  classical
  let G : Ω → Prop := fun w => ∃ c : Finset k, ∀ W : ValuationSubring Ω, x ∈ W → (∀ a ∈ c, algebraMap k Ω a ∈ W ∧ W.valuation (x - algebraMap k Ω a) = 1) → w ∈ W
  have b : ∀ (f : Ω → Ω → Ω), (∀ (W : ValuationSubring Ω) a b, a ∈ W → b ∈ W → f a b ∈ W) → ∀ {a b}, G a → G b → G (f a b) := fun f o _ _ ⟨c, u⟩ ⟨d, v⟩ =>
    ⟨c ∪ d, fun W m n => o W _ _ (u W m fun a e => n a (Finset.mem_union_left _ e)) (v W m fun a e => n a (Finset.mem_union_right _ e))⟩
  have mu := @b (· * ·) fun _ _ _ => mul_mem
  have g1 : ∀ a, G (algebraMap k Ω a) := fun a => ⟨{a}, fun W _ n => (n a (by simp)).1⟩
  have g2 : ∀ f : k[X], G (aeval x f) ∧ G (aeval x f)⁻¹ := fun f => by
    refine Submonoid.closure_induction ?_ (by simpa using g1 1) (fun _ _ _ _ u v => by rw [map_mul, mul_inv]; exact ⟨mu u.1 v.1, mu u.2 v.2⟩) (IsAlgClosed.splits f)
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [aeval_C, ← map_inv₀]; exact ⟨g1 _, g1 _⟩
    · exact ⟨⟨{-a}, fun W _ n => by simpa using ((NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ _ _).1 (n (-a) (by simp)).2).2.1⟩, {-a}, fun W _ n => by simpa using ((NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ _ _).1 (n (-a) (by simp)).2).2.2⟩
  choose c hc using fun u : k⟮x⟯ => show G u by
    obtain ⟨f, g, e⟩ := (mem_adjoin_simple_iff k _).1 u.2
    rw [e, div_eq_mul_inv]; exact mu (g2 f).1 (g2 g).2
  exact ⟨(minpoly k⟮x⟯ w).coeffs.biUnion c, fun W m n => rc_min W h.isIntegral fun u o => hc u W m fun a e => n a (Finset.mem_biUnion.2 ⟨u, o, e⟩)⟩
omit [IsAlgClosed k] in
theorem condition_comap_of_semilinear {O : ValuationSubring k} {R : ValuationSubring Ω} (h : LiesOverGaussPoint O x R) (s : RingAut Ω) (σ : RingAut k) (a : s x = x) (b : ∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c)) (c : SurfaceActionWeightCriterion.PreservesValuationSubring₃ σ O) :
    LiesOverGaussPoint O x (R.comap (s : Ω →+* Ω)) := by
  refine ⟨fun a => ?_, fun u m => (SurfaceActionWeightCriterion.valuation_map_eq_one_iff (e := (s : Ω →+* Ω)) (V := R) (fun _ => Iff.rfl) _).1 ?_⟩
  · rw [ValuationSubring.mem_comap, RingHom.coe_coe, b, h.1, c]
  · rw [RingHom.coe_coe, map_sub, a, b]
    exact h.2 _ ((c u).2 m)
variable [CharZero k] [IsAlgClosed Ω] [Algebra.IsAlgebraic k⟮x⟯ Ω] (ht : Transcendental k x) {O : ValuationSubring k} {R : ValuationSubring Ω} (gs : LiesOverGaussPoint O x R)
include ht gs
theorem rc_tame {p : ℕ} {B : Type} [Group B] [TopologicalSpace B] [Pf B] {z : Ω} (ρ : MulAction.stabilizer (Ω ≃ₐ[k⟮x⟯] Ω) z →ₜ* B)
    (pp : ∀ U : OpenSubgroup ρ.toMonoidHom.range, ∃ e, U.toSubgroup.index = p ^ e) (p1 : O.valuation p = 1) (s) (i : IsInertiaMap R s.1) : ρ s = 1 := by
  have := isGalois_of_isAlgClosed_of_charZero k⟮x⟯
  by_contra h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := ρ s)) (Ne.symm h)
  obtain ⟨e, he⟩ := pp (U.toOpenSubgroup.comap ρ.toMonoidHom.range.subtype continuous_subtype_val)
  let H := (U.toSubgroup.comap ρ.toMonoidHom).map (Subgroup.subtype _)
  have o : IsOpen (H : Set (Ω ≃ₐ[k⟮x⟯] Ω)) := (stabilizer_isOpen_of_isIntegral z).isOpenMap_subtype_val _ (U.isOpen.preimage ρ.continuous)
  obtain ⟨t, m, u⟩ := (InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩).le ((mem_fixingSubgroup_iff _ s.1).2 fun w m =>
    MarkedExtensions₂.M.eq_of_tame_inertia_pow_apply_eq (K := k) R s.1.toRingEquiv (s.1.restrictScalars k).commutes i (fun y => ((gaussPoints_holds k _ x ht O).2 R gs).2.2 y (Algebra.IsAlgebraic.isAlgebraic y)) (n := p ^ e)
      (by rw [Nat.cast_pow, map_pow, ← map_natCast (algebraMap k Ω), (NodalCurveReduction.valuation_map_eq_one_iff₃ _ gs.1 _).2 p1, one_pow]) (by
        have a := (U.toSubgroup.comap ρ.toMonoidHom.range.subtype).pow_index_mem ⟨ρ s, s, rfl⟩
        erw [he] at a
        rw [RingAut.coe_pow]
        exact (congrFun (AlgEquiv.coe_pow s.1 _) w).symm.trans (m ⟨_, s ^ p ^ e, show ρ _ ∈ U from map_pow ρ s _ ▸ a, rfl⟩)))
  exact hU m (congrArg ρ (Subtype.ext u))
theorem rc_fr {L : IntermediateField ℚ k} [Algebra.IsAlgebraic L k] {l : ℕ} (hl : l.Prime) (l1 : O.valuation l < 1) (l2 : ∀ a ∈ L, a ∈ O → ∃ m : ℕ, O.valuation (a - m) < 1) (S : Finset Ω) :
    (∀ a ∈ O, ∃ m, 1 ≤ m ∧ O.valuation (a - a ^ l ^ m) < 1) ∧ ∃ (s : RingAut Ω) (σ : k ≃ₐ[L] k) (n : ℕ), n ≠ 0 ∧ s x = x ∧ (∀ z ∈ S, s z = z) ∧ (∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c)) ∧ SurfaceActionWeightCriterion.PreservesValuationSubring₃ s R ∧
      ∀ a ∈ O, O.valuation (σ a - a ^ l ^ n) < 1 := by
  have : IsAlgClosure L k := ⟨inferInstance, inferInstance⟩
  obtain ⟨K, E, D, _, _, _, _, _, _, _, π, i, r, -, p2, p3, p4, p5, p6, -⟩ := MarkedExtensions₂.M.decompositionGroupResidueField_holds L k O
  have := Fact.mk hl
  have : CharP E l := (CharP.charP_iff_prime_eq_zero hl).2 (by simpa using (p2 l).2 l1)
  have := IsAlgClosure.isAlgClosed K (K := E)
  obtain ⟨d, hd⟩ := p5 (.ofRingEquiv (f := frobeniusEquiv E l) fun a => by
    obtain ⟨y, ⟨u, v⟩, e⟩ := (p3 _).1 ⟨a, rfl⟩
    obtain ⟨m, o⟩ := l2 y (v ▸ u.2) y.2
    rw [← e, sub_eq_zero.1 ((map_sub π y m).symm.trans ((p2 _).2 o))]; simp)
  have kp := fun d => (p4 _).1 ⟨d, rfl⟩
  have w : ∀ n, ∀ a ∈ O, O.valuation ((i d ^ n) a - a ^ l ^ n) < 1 := fun n a m => by
    refine map_pow i d n ▸ (p2 (⟨_, (kp (d ^ n) a).2 m⟩ - ⟨a, m⟩ ^ l ^ n)).1 ?_
    rw [map_sub, p6 (d ^ n) ⟨a, m⟩ _ rfl, map_pow, hd, AlgEquiv.coe_pow, map_pow, sub_eq_zero]
    exact congrFun (coe_iterateFrobenius E l n).symm _
  refine ⟨fun a m => (exists_pow_algEquiv_fixes_finset₂ (i d) {a}).imp fun n u => ⟨u.1, by simpa only [u.2 a (by simp)] using w n a m⟩, ?_⟩
  have tb := isTranscendenceBasis_single_of_isAlgebraic ht inferInstance
  obtain ⟨γ, g1, g2⟩ := AbsoluteGenusZero.ex_core (i d).toRingEquiv _ _ (.refl _) tb tb
  have g' := condition_comap_of_semilinear gs γ _ (g1 0) g2 (kp d)
  have := isGalois_of_isAlgClosed_of_charZero k⟮x⟯
  obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := k⟮x⟯) R (R.comap (γ : Ω →+* Ω)) (ValuationSubring.ext _ _ fun u => ⟨MarkedExtensions₂.M.gaussPoint_mem_of_mem_adjoin_simple gaussPoints_holds ht gs g' u.2, MarkedExtensions₂.M.gaussPoint_mem_of_mem_adjoin_simple gaussPoints_holds ht g' gs u.2⟩)
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (((MarkedExtensions₂.trdeg_eq_of_isAlgebraic_tower L k Ω).2 ‹_›).symm.trans (by simpa using tb.cardinalMk_eq_trdeg.symm)) _ (mem_adjoin_simple_self L x) fun a => ht (a.tower_top _)).2
  have := isGalois_of_isAlgClosed_of_charZero L⟮x⟯
  have a : ∀ c, γ (g (algebraMap k Ω c)) = algebraMap k Ω (i d c) := fun c => (congrArg γ ((g.restrictScalars k).commutes c)).trans (g2 c)
  let s : Ω ≃ₐ[L⟮x⟯] Ω := .ofRingEquiv (f := γ * g.toRingEquiv) fun y => rc_eq (k := L) (γ * g.toRingEquiv : RingAut Ω) (fun c => (a c).trans (congrArg _ ((i d).commutes c)))
    (S := {x}) (fun _ (e : _ = x) => e ▸ (congrArg γ (g.commutes (AdjoinSimple.gen k x))).trans (g1 0)) y y.2
  obtain ⟨n, n0, hn⟩ := exists_pow_algEquiv_fixes_finset₂ s S
  have b : ∀ n : ℕ, (∀ c, (s ^ n) (algebraMap k Ω c) = algebraMap k Ω ((i d ^ n) c)) ∧ SurfaceActionWeightCriterion.PreservesValuationSubring₃ (s ^ n) R := fun n => by
    induction n with
    | zero => exact ⟨fun _ => rfl, fun _ => Iff.rfl⟩
    | succ n ih => rw [pow_succ, pow_succ]; exact ⟨fun c => (congrArg (s ^ n) (a c)).trans (ih.1 _), fun y => (ih.2 _).trans (hg y)⟩
  exact ⟨(s ^ n).toRingEquiv, i d ^ n, n, n0.ne', (s ^ n).commutes (AdjoinSimple.gen L x), hn, (b n).1, (b n).2, w n⟩
end
end ProPGrothendieck.IR.SingleIrreducibleLayer
