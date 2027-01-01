import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.CappedGroups.StabiliserGenerator
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.CappedGroups.TowerAction

open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity)
open AbsoluteGrothendieck.CrossedProductTowers.GA (ratFunc_map_mem_subfield_of_const_of_X)
open AbsoluteGrothendieck.L0 (CtxAtEveryPrime GaussField₂ Qb)


namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.GA (epsK_isPrimitiveRoot epsK_succ_pow
  image_zpowers_eq_zpowers_map)
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem mem_cyc_iff_mem_closure_zpowers₄_atEveryPrime (hV : IsOpen (V : Set X.F)) (d : ↥(T.D ⊓ V)) (d' : X.F) :
    d' ∈ Cyc (d : X.F) ↔ ∃ e : ↥(T.D ⊓ V), (e : X.F) = d' ∧
      infToGaloisGroupAtEveryPrime T V e ∈ closure (Subgroup.zpowers (infToGaloisGroupAtEveryPrime T V d) : Set (T.KK ≃ₐ[T.M V] T.KK)) := by
  have : IsGalois (T.M V) T.KK := isGalois_over_fixedField₂_atEveryPrime T V
  have : CompactSpace ↥(T.D ⊓ V) := compactSpace_inf_of_isOpen₅_atEveryPrime T V hV
  have : T2Space (T.KK ≃ₐ[T.M V] T.KK) := krullTopology_t2
  have hce : Topology.IsClosedEmbedding (Subtype.val : ↥(T.D ⊓ V) → X.F) :=
    (ga_closedInf_atEveryPrime T V hV).isClosedEmbedding_subtypeVal
  have hφ : Topology.IsClosedEmbedding (infToGaloisGroupAtEveryPrime T V) :=
    (continuous_infToGaloisGroup_atEveryPrime T V).isClosedEmbedding (infToGaloisGroup_injective_atEveryPrime T V)
  have e1 : ((Subgroup.zpowers (d : X.F) : Subgroup X.F) : Set X.F) =
      Subtype.val '' (Subgroup.zpowers d : Set ↥(T.D ⊓ V)) :=
    (image_zpowers_eq_zpowers_map (T.D ⊓ V).subtype d).symm
  have e2 := image_zpowers_eq_zpowers_map (infToGaloisGroupAtEveryPrime T V) d
  unfold Cyc
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, e1, hce.closure_image_eq, ← e2,
    hφ.closure_image_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, rfl, ⟨e, he, rfl⟩⟩
  · rintro ⟨e, rfl, ⟨e', he', hee⟩⟩
    exact ⟨e, (infToGaloisGroup_injective_atEveryPrime T V hee) ▸ he', rfl⟩

theorem exists_stabiliser_generator_atEveryPrime (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) :
    ∃ d : ↥(T.D ⊓ V), T.Gen V O d ∧
      ∀ σ : T.KK ≃ₐ[T.M V] T.KK, σ ∈ closure (Subgroup.zpowers (infToGaloisGroupAtEveryPrime T V d) : Set (T.KK ≃ₐ[T.M V] T.KK)) ↔
        ∀ z : T.KK, z ∈ O.1 ↔ σ z ∈ O.1 := by
  have := finiteDimensional_fixedField₂_atEveryPrime T hV
  have := isGalois_over_fixedField₂_atEveryPrime T V
  obtain ⟨t, ht, hpar⟩ := exists_isUnif_and_parameter₃_atEveryPrime T V hV O
  obtain ⟨νg, hν1, hν2⟩ := placeStabiliserProP_holds (Qb p) (T.M V) p T.KK (algClosureRootOfUnity p) O.1 (placeBelow₅AtEveryPrime T V O) t
    (proP_galoisGroup_fixedField₂_atEveryPrime T V hV) (fun a => ⟨epsK_isPrimitiveRoot p a, epsK_succ_pow p a⟩) rfl ht
  obtain ⟨d, rfl⟩ := infToGaloisGroup_surjective_atEveryPrime T V hV νg
  refine ⟨d, ⟨fun d' => ?_, fun t' s k ht' hs => ?_⟩, hν1⟩
  · rw [mem_cyc_iff_mem_closure_zpowers₄_atEveryPrime T V hV]
    constructor
    · rintro ⟨e, rfl, he⟩
      refine ⟨e.2.2, e.2.1, fun z => ?_⟩
      rw [(hν1 _).mp he z, infToGaloisGroup_apply_atEveryPrime]
    · rintro ⟨hdV, hdD, hm⟩
      refine ⟨⟨d', hdD, hdV⟩, rfl, (hν1 _).mpr fun z => ?_⟩
      rw [infToGaloisGroup_apply_atEveryPrime]; exact hm z
  · rw [valuation_eq_of_parameter₄_atEveryPrime T V ht' hpar] at hs
    have := hν2 s k hs
    rwa [infToGaloisGroup_apply_atEveryPrime] at this

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA



namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.GA (epsK_ne_zero)
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem exists_finrank_eq_prime_pow_atEveryPrime (hV : IsOpen (V : Set X.F)) (E : IntermediateField (T.M V) T.KK)
    [FiniteDimensional (T.M V) E] [IsGalois (T.M V) E] : ∃ n, Module.finrank (T.M V) E = p ^ n := by
  have := isGalois_over_fixedField₂_atEveryPrime T V
  rw [IntermediateField.finrank_eq_fixingSubgroup_index]
  exact proP_galoisGroup_fixedField₂_atEveryPrime T V hV _ (IntermediateField.fixingSubgroup_isOpen E)
    ((InfiniteGalois.normal_iff_isGalois E).mpr inferInstance)

theorem stabiliser_generator_mem_atEveryPrime {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) :
    ν ∈ T.D ⊓ V ∧ ∀ z, z ∈ O.1 ↔ T.a ν z ∈ O.1 := by
  obtain ⟨hv, hd, hm⟩ := (h.1 ν).mp (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))
  exact ⟨⟨hd, hv⟩, hm⟩

theorem stabiliser_generator_unique₂_atEveryPrime (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) {ν1 ν2 : X.F}
    (h1 : T.Gen V O ν1) (h2 : T.Gen V O ν2) : ν1 = ν2 := by
  have := finiteDimensional_fixedField₂_atEveryPrime T hV
  have := isGalois_over_fixedField₂_atEveryPrime T V
  obtain ⟨t, ht, hpar⟩ := exists_isUnif_and_parameter₃_atEveryPrime T V hV O
  obtain ⟨m1, s1⟩ := stabiliser_generator_mem_atEveryPrime T V h1
  obtain ⟨m2, s2⟩ := stabiliser_generator_mem_atEveryPrime T V h2
  set σ1 := infToGaloisGroupAtEveryPrime T V ⟨ν1, m1⟩
  set σ2 := infToGaloisGroupAtEveryPrime T V ⟨ν2, m2⟩
  have hk : ∀ c : Qb p, algebraMap (Qb p) T.KK c ∈ O.1 := O.2.1
  have hst1 : stabilisesValuationRing O.1 σ1 := fun z => by rw [infToGaloisGroup_apply_atEveryPrime]; exact s1 z
  have hst2 : stabilisesValuationRing O.1 σ2 := fun z => by rw [infToGaloisGroup_apply_atEveryPrime]; exact s2 z
  have hfix : ∀ z, (σ1⁻¹ * σ2) z = z := by
    intro z
    let E := FiniteGaloisIntermediateField.adjoin (T.M V) {z}
    obtain ⟨s, e, -, hs0, -, hediv, hval, -, -, -, hf, -⟩ :=
      stabiliser_action_finite_level (O := O.1) (V := placeBelow₅AtEveryPrime T V O) rfl ht E.toIntermediateField
    obtain ⟨n, hn⟩ := exists_finrank_eq_prime_pow_atEveryPrime T V hV E.toIntermediateField
    rw [hn] at hediv
    obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hediv
    have a1 : actsByConstant O.1 σ1 s (algClosureRootOfUnity p a) := by
      have := h1.2 _ s a hpar hval.symm
      unfold actsByConstant congruentToConstant; rwa [infToGaloisGroup_apply_atEveryPrime]
    have a2 : actsByConstant O.1 σ2 s (algClosureRootOfUnity p a) := by
      have := h2.2 _ s a hpar hval.symm
      unfold actsByConstant congruentToConstant; rwa [infToGaloisGroup_apply_atEveryPrime]
    have a3 := acts_comp hk (stabilisesValuationRing_inv hst1) hs0 (actsByConstant_inv hk hst1 hs0 (epsK_ne_zero p a) a1) a2
    rw [inv_mul_cancel₀ (epsK_ne_zero p a)] at a3
    exact hf _ (stabilisesValuationRing_mul (stabilisesValuationRing_inv hst1) hst2) a3 z
      (FiniteGaloisIntermediateField.subset_adjoin (T.M V) {z} rfl)
  have e : σ1 = σ2 := by
    have : σ1⁻¹ * σ2 = 1 := AlgEquiv.ext hfix
    exact (inv_mul_eq_one.mp this)
  exact congrArg Subtype.val (infToGaloisGroup_injective_atEveryPrime T V e)

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA



namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 Polynomial

noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.GA (mem_gaussField_of_mem_constants)
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem embedding_constant_mem_baseField_atEveryPrime {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (c : Qb p) :
    io (algebraMap (RatFunc (Qb p)) T.KK (algebraMap (Qb p) (RatFunc (Qb p)) c)) ∈ G.FF := by
  rw [← IsScalarTower.algebraMap_apply, hio]
  exact mem_gaussField_of_mem_constants G ((G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)

theorem isAlgebraicOverSubfield_embedding₂_atEveryPrime {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : isAlgebraicOverSubfield G.FF (io T.x)) {z : T.KK} (hz : IsAlgebraic (RatFunc (Qb p)) z) : isAlgebraicOverSubfield G.FF (io z) := by
  let K1 : IntermediateField G.FF G.CC := IntermediateField.adjoin G.FF {io T.x}
  have hix : IsIntegral G.FF (io T.x) := isAlgebraicOverSubfield_iff_isIntegral.mp hx
  have : FiniteDimensional G.FF K1 := IntermediateField.adjoin.finiteDimensional hix
  let ψ0 : RatFunc (Qb p) →+* G.CC := io.comp (algebraMap (RatFunc (Qb p)) T.KK)
  have hψ : ∀ r, ψ0 r ∈ K1.toSubfield := ratFunc_map_mem_subfield_of_const_of_X ψ0 K1.toSubfield
    (fun c => K1.algebraMap_mem ⟨_, embedding_constant_mem_baseField_atEveryPrime T G io hio c⟩)
    (IntermediateField.mem_adjoin_simple_self G.FF (io T.x))
  let ψ : RatFunc (Qb p) →+* K1 := ψ0.codRestrict K1 hψ
  obtain ⟨P, hP0, hPz⟩ := hz
  have hQ0 : P.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).mpr hP0
  have hQz : aeval (io z) (P.map ψ) = 0 := by
    rw [aeval_def, eval₂_map]
    have e : (algebraMap K1 G.CC).comp ψ = io.comp (algebraMap (RatFunc (Qb p)) T.KK) := rfl
    rw [e, ← Polynomial.hom_eval₂, ← aeval_def, hPz, map_zero]
  have hi1 : IsIntegral K1 (io z) := (IsAlgebraic.isIntegral ⟨_, hQ0, hQz⟩)
  exact isAlgebraicOverSubfield_iff_isIntegral.mpr (isIntegral_trans (R := G.FF) (A := K1) _ hi1)

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA



namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem aut_embedding_mem_range₂_atEveryPrime {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (σ : RingAut G.CC)
    (hσ : ∀ c : T.M V, σ (io c) = io c) (z : T.KK) : σ (io z) ∈ io.range := by
  have hn := normal_over_fixedField₂_atEveryPrime T V
  set P0 := minpoly (T.M V) z
  have hP0 : P0 ≠ 0 := minpoly.ne_zero (hn.isIntegral z)
  set P1 := P0.map (algebraMap (T.M V) T.KK)
  have hsp : P1.Splits := hn.splits z
  have hP1 : P1 ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (T.M V) T.KK).injective).mpr hP0
  refine hsp.mem_range_of_isRoot hP1 ?_
  set Q := P1.map io
  have hQσ : Q.map (σ : G.CC →+* G.CC) = Q := by
    show ((P0.map (algebraMap (T.M V) T.KK)).map io).map (σ : G.CC →+* G.CC) =
      (P0.map (algebraMap (T.M V) T.KK)).map io
    rw [Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun c => hσ c
  have hQ : Q.eval (io z) = 0 := by
    rw [eval_map, Polynomial.eval₂_at_apply, eval_map, ← aeval_def, minpoly.aeval, map_zero]
  show Q.eval ((σ : G.CC →+* G.CC) (io z)) = 0
  rw [← hQσ, eval_map, Polynomial.eval₂_at_apply, hQ, map_zero]

theorem exists_stabiliser_action_gaussPoint_key_atEveryPrime (hV : IsOpen (V : Set X.F)) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (σ : RingAut G.CC)
    (hσ : ∀ c : T.M V, σ (io c) = io c) : ∃ d, d ∈ T.D ⊓ V ∧ ∀ z, σ (io z) = io (T.a d z) := by
  have hr := aut_embedding_mem_range₂_atEveryPrime T V G io σ hσ
  choose f hf using hr
  have inj := io.injective
  let g : T.KK →ₐ[T.M V] T.KK :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, map_add, hf, hf])
      commutes' := fun c => inj (by rw [hf]; exact hσ c) }
  have : Algebra.IsAlgebraic (T.M V) T.KK := (normal_over_fixedField₂_atEveryPrime T V).toIsAlgebraic
  let γ := AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g)
  obtain ⟨d, ⟨hd, hγ⟩, -⟩ := existsUnique_algEquiv_eq_action_atEveryPrime T V hV γ
  refine ⟨d, hd, fun z => ?_⟩
  rw [← hγ z, ← hf z]
  rfl

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA



namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem exists_eventually_aut_embedding_eq_action_atEveryPrime (hV : IsOpen (V : Set X.F)) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : isAlgebraicOverSubfield G.FF (io T.x)) :
    ∃ q : G.De → X.F, G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z) := by
  classical
  have := finiteDimensional_fixedField₂_atEveryPrime T hV
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := RatFunc (Qb p)) (M := T.M V)
  let S : Finset G.CC := insert (io T.x) (Finset.univ.image fun i => io (b i : T.KK))
  have hS : finsetAlgebraicOver G.FF S := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      exact isAlgebraicOverSubfield_embedding₂_atEveryPrime T G io hio hx
        ((IntermediateField.isAlgebraic_iff).mp (Algebra.IsAlgebraic.isAlgebraic (b i)))
  have hfixM : ∀ σ : G.De, (∀ s ∈ S, σ.1 s = s) → ∀ c : T.M V, σ.1 (io c) = io c := by
    intro σ hσ
    have hR : ∀ r : RatFunc (Qb p), σ.1 (io (algebraMap _ T.KK r)) = io (algebraMap _ T.KK r) := fun r =>
      ratFunc_map_mem_subfield_of_const_of_X (io.comp (algebraMap (RatFunc (Qb p)) T.KK))
        (RingHom.eqLocusField (σ.1 : G.CC →+* G.CC) (RingHom.id G.CC))
        (fun c => σ.2.2 _ (embedding_constant_mem_baseField_atEveryPrime T G io hio c)) (hσ _ (Finset.mem_insert_self _ _)) r
    let P : Submodule (RatFunc (Qb p)) (T.M V) :=
      { carrier := {y | σ.1 (io y) = io y}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq, IntermediateField.coe_add, map_add] at *
          rw [ha, hb]
        zero_mem' := by simp
        smul_mem' := fun r y hy => by
          simp only [Set.mem_setOf_eq] at *
          rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, map_mul, hy, hR] }
    have hle : Submodule.span (RatFunc (Qb p)) (Set.range b) ≤ P := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hσ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    intro c
    exact hle (hb ▸ Submodule.mem_top)
  have key := fun (σ : G.De) hσ => exists_stabiliser_action_gaussPoint_key_atEveryPrime T V hV G io σ.1 (hfixM σ hσ)
  refine ⟨fun σ => if h : (∀ s ∈ S, σ.1 s = s) then (key σ h).choose else 1, S, hS, fun σ hσ => ?_⟩
  simp only [dif_pos hσ]
  exact (key σ hσ).choose_spec
variable (p)

theorem gal_main_atEveryPrime : GaloisTheoryStatementAtEveryPrime p := by
  intro X A T V hV
  have := finiteDimensional_fixedField₂_atEveryPrime T hV
  refine ⟨finiteDimensional_fixedField₂_atEveryPrime T hV, isGalois_over_fixedField₂_atEveryPrime T V, existsUnique_algEquiv_eq_action_atEveryPrime T V hV, fun V' hV' h => finrank_fixedField_eq_relIndex_mul₇_atEveryPrime T hV V' hV' h, exists_open_mem_fixedField₄_atEveryPrime T,
    fun O => ?_, fun O O' => same_trace_iff_exists_moves₃_atEveryPrime T V hV O O', fun n G io hio hx => exists_eventually_aut_embedding_eq_action_atEveryPrime T V hV G io hio hx⟩
  obtain ⟨t, -, ht⟩ := exists_isUnif_and_parameter₃_atEveryPrime T V hV O
  obtain ⟨d, hd, -⟩ := exists_stabiliser_generator_atEveryPrime T V hV O
  exact ⟨⟨_, ht⟩, ⟨d, hd, fun ν hν => stabiliser_generator_unique₂_atEveryPrime T V hV O hν hd⟩⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA
