import ForMathlib.Compatibility.MemLp
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.CurveModel.ExistenceOverPerfectField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.FieldTheory.FiniteExtensions.AdjoinRangeFiniteDimensional
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DimensionTheory.KrullCurveThroughTwoPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothProper.ConnectingPointsProper
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalMaps.DomainValuationRingStalk
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.CurveStalkValuationRing
section
namespace FermatProofs.S_AlgebraicGeometry_exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one
attribute [-instance] AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply

set_option autoImplicit false

universe u v

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve

namespace NormalizationOpenCurve

section Extend

variable {K : Type u} [Field K]

theorem fromSpecStalk_comp_eq {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K)) (z : C) :
    C.fromSpecStalk z ≫ c =
      Spec.map (CommRingCat.ofHom ((C.presheaf.germ ⊤ z trivial).hom.comp
        (c.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom))) := by
  refine ext_of_isAffine ?_
  set θ : K →+* C.presheaf.stalk z := (C.presheaf.germ ⊤ z trivial).hom.comp
    (c.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
  have h1 : (Spec.map (CommRingCat.ofHom θ)).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom θ ≫
        (Scheme.ΓSpecIso (C.presheaf.stalk z)).inv := by
    rw [← Iso.inv_comp_eq]
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  have h2 : CommRingCat.ofHom θ =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ c.appTop ≫ C.presheaf.germ ⊤ z trivial := by
    ext a
    rfl
  have h3 : (Spec (C.presheaf.stalk z)).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (C.presheaf.stalk z)).Opens) ≤ ⊤)).op = 𝟙 _ := by
    rw [show (homOfLE _).op = 𝟙 (Opposite.op ⊤) from Subsingleton.elim _ _]
    exact CategoryTheory.Functor.map_id _ _
  rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, h3, Category.comp_id, h1, h2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Extend

section Centre

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]

open AlgebraicGeometry (valuationRing_stalk_of_smoothOfRelativeDimension_one)
open FermatProofs.S_AlgebraicGeometry_Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk.ValuativePartialMap (ofHom_algebraMap_stalk_functionField)
open FermatProofs.S_AlgebraicGeometry_exists_smoothProperCurve_hom_comp_eq_of_ringKrullDim_eq_one.NormalizationCurveExtension (existence_of_isProper)
theorem exists_place_le_and_subset_nonunits (M : CurveModel k L) (A : Type u) [CommRing A]
    [Algebra k A] [Algebra A L] [IsScalarTower k A L]
    (hinj : Function.Injective (algebraMap A L)) (𝔪 : Ideal A) [h𝔪 : 𝔪.IsMaximal] (h𝔪0 : 𝔪 ≠ ⊥) :
    ∃ P : Place k L, (∀ a : A, algebraMap A L a ∈ P.toValuationSubring) ∧
      ∀ m ∈ 𝔪, algebraMap A L m ∈ P.toValuationSubring.nonunits := by
  classical
  set ι := algebraMap A L with hι

  let A' : Subring L := ι.range
  let e : A ≃+* A' := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun x y h => hinj (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  let I : Ideal A' := 𝔪.comap e.symm.toRingHom
  have hI : I ≠ ⊤ := Ideal.comap_ne_top _ h𝔪.ne_top
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hAmem : ∀ a : A, ι a ∈ V := fun a => hAV ⟨a, rfl⟩
  have hmnon : ∀ m ∈ 𝔪, ι m ∈ V.nonunits := by
    intro m hm
    refine hIV ⟨e m, ?_, rfl⟩
    change e.symm.toRingHom (e m) ∈ 𝔪
    simpa using hm
  have hkV : ∀ a : k, algebraMap k L a ∈ V := fun a => by
    rw [IsScalarTower.algebraMap_apply k A L]; exact hAmem _

  obtain ⟨m, hm𝔪, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔪0
  have hVtop : V ≠ ⊤ := by
    intro hV
    have h1 : ι m ∈ V.nonunits := hmnon m hm𝔪
    rw [ValuationSubring.mem_nonunits_iff_or] at h1
    rcases h1 with h1 | h1
    · exact hm0 (hinj (by rw [h1, map_zero]))
    · exact h1 (hV ▸ ValuationSubring.mem_top _)

  let C := M.C
  let kV : k →+* V := (algebraMap k L).codRestrict V.toSubring hkV
  let i₂ : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom kV)
  let eKL : C.presheaf.stalk (genericPoint C) ⟶ CommRingCat.of L :=
    CommRingCat.ofHom (M.functionFieldEquiv.symm : C.functionField →+* L)
  let i₁ : Spec (CommRingCat.of L) ⟶ C := Spec.map eKL ≫ C.fromSpecStalk (genericPoint C)
  have hsq : i₁ ≫ M.toBase = Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ i₂ := by
    simp only [i₁, i₂, Category.assoc, fromSpecStalk_comp_eq, ← Spec.map_comp]
    congr 1
    ext a
    change M.functionFieldEquiv.symm (baseToFunctionField M.toBase a) = algebraMap k L a
    rw [← M.functionFieldEquiv_algebraMap, RingEquiv.symm_apply_apply]
  obtain ⟨l, hl₁, hl₂⟩ := (existence_of_isProper M.toBase
    { R := V, K := L, i₁ := i₁, i₂ := i₂, commSq := ⟨hsq⟩ }).exists_lift

  let θ := Scheme.stalkClosedPointTo l
  have : IsLocalHom θ.hom := inferInstanceAs (IsLocalHom (Scheme.stalkClosedPointTo l).hom)
  have hθl : Spec.map θ ≫ C.fromSpecStalk _ = l := Scheme.Spec_stalkClosedPointTo_fromSpecStalk l
  let g : C.presheaf.stalk (l (IsLocalRing.closedPoint V)) →+* L :=
    (M.functionFieldEquiv.symm : C.functionField →+* L).comp
      (algebraMap (C.presheaf.stalk (l (IsLocalRing.closedPoint V))) C.functionField)
  have hg : Function.Injective g :=
    M.functionFieldEquiv.symm.injective.comp
      (IsFractionRing.injective (C.presheaf.stalk (l (IsLocalRing.closedPoint V))) C.functionField)

  have hcompat : ∀ s, algebraMap V L (θ.hom s) = g s := by
    have key : θ ≫ CommRingCat.ofHom (algebraMap V L) =
        C.presheaf.stalkSpecializes (genericPoint_specializes (l (IsLocalRing.closedPoint V))) ≫
          eKL := by
      apply Spec.map_injective
      rw [← cancel_mono (C.fromSpecStalk (l (IsLocalRing.closedPoint V))), Spec.map_comp,
        Category.assoc, hθl, hl₁, Spec.map_comp, Category.assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    intro s
    have h1 := congrArg (fun φ : C.presheaf.stalk _ ⟶ CommRingCat.of L => φ.hom s) key
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h1
    rw [h1]
    change M.functionFieldEquiv.symm ((C.presheaf.stalkSpecializes
      (genericPoint_specializes (l (IsLocalRing.closedPoint V)))).hom s) = g s
    rw [← ofHom_algebraMap_stalk_functionField]
    rfl

  have hvz : ValuationRing (C.presheaf.stalk (l (IsLocalRing.closedPoint V))) :=
    valuationRing_stalk_of_smoothOfRelativeDimension_one M.toBase _
  let W : ValuationSubring L :=
    { toSubring := g.range
      mem_or_inv_mem' := fun x => by
        rcases ValuationRing.isInteger_or_isInteger
          (C.presheaf.stalk (l (IsLocalRing.closedPoint V))) (M.functionFieldEquiv x) with ⟨s, hs⟩ | ⟨s, hs⟩
        · refine Or.inl ⟨s, ?_⟩
          change M.functionFieldEquiv.symm (algebraMap _ _ s) = x
          rw [hs, RingEquiv.symm_apply_apply]
        · refine Or.inr ⟨s, ?_⟩
          change M.functionFieldEquiv.symm (algebraMap _ _ s) = x⁻¹
          rw [hs, ← map_inv₀, RingEquiv.symm_apply_apply] }
  have hsub : W.toSubring ≤ V.toSubring := by
    rintro _ ⟨s, rfl⟩
    rw [← hcompat]
    exact (θ.hom s).2
  have hWV : W.toLocalSubring ≤ V.toLocalSubring := by
    refine ⟨hsub, ⟨?_⟩⟩
    intro a hu
    obtain ⟨s, hs⟩ : (a : L) ∈ g.range := a.2
    have e0 : Subring.inclusion hsub a = θ.hom s := by
      apply Subtype.ext
      change (a : L) = algebraMap V L (θ.hom s)
      rw [hcompat, hs]
    have hu0 : IsUnit (θ.hom s) := by
      have hu' := e0 ▸ hu
      exact hu'
    have hs' : IsUnit s := (isUnit_map_iff θ.hom s).mp hu0
    rw [show a = g.rangeRestrict s from Subtype.ext hs.symm]
    exact hs'.map _
  have hVW : V.toLocalSubring ≤ W.toLocalSubring := W.isMax_toLocalSubring hWV
  have hVsub : ∀ v : V, (v : L) ∈ g.range := fun v => hVW.1 v.2

  have hθbij : Function.Bijective θ.hom := by
    constructor
    · intro s t hst
      apply hg
      rw [← hcompat, ← hcompat, hst]
    · intro v
      obtain ⟨s, hs⟩ := hVsub v
      exact ⟨s, Subtype.ext ((hcompat s).trans hs)⟩
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  let eθ : C.presheaf.stalk (l (IsLocalRing.closedPoint V)) ≃+* V :=
    RingEquiv.ofBijective (θ.hom : C.presheaf.stalk (l (IsLocalRing.closedPoint V)) →+* V) hθbij
  have : IsNoetherianRing V := isNoetherianRing_of_ringEquiv _ eθ
  have hPIR : IsPrincipalIdealRing V :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain V).out 2 1).mp (show ValuationRing V from inferInstance)
  exact ⟨⟨V, hkV, hVtop, hPIR⟩, hAmem, hmnon⟩

end Centre

section Main

theorem isClosed_singleton_opens {X : Scheme.{u}} (U : X.Opens) (x : X) (hx : x ∈ U)
    (hcl : IsClosed ({x} : Set X)) : IsClosed ({(⟨x, hx⟩ : U)} : Set U) := by
  have : ({(⟨x, hx⟩ : U)} : Set U) = U.ι ⁻¹' {x} := by
    ext u
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Scheme.Opens.ι_apply]
    constructor
    · rintro rfl; rfl
    · intro h; exact Subtype.ext h
  rw [this]
  exact hcl.preimage U.ι.continuous

open FermatProofs.S_AlgebraicGeometry_Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk.ValuativePartialMap (ofHom_algebraMap_stalk_functionField partialMap_fromFunctionField_eq_of_mem)
open FermatProofs.S_AlgebraicGeometry_exists_smoothProperCurve_hom_comp_eq_of_ringKrullDim_eq_one.NormalizationCurveExtension (exists_transcendental_finiteDimensional isSeparated_of_over)
theorem _root_.AlgebraicGeometry.exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (y : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated y] [LocallyOfFiniteType y] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : ringKrullDim A = 1) (φ : Spec (CommRingCat.of A) ⟶ Y)
    (hφ : φ ≫ y = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    ∃ (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) (_ : IsProper c)
      (_ : SmoothOfRelativeDimension 1 c) (_ : IsIntegral C) (U : C.Opens)
      (ψ : (U : Scheme.{u}) ⟶ Y), ψ ≫ y = U.ι ≫ c ∧
      ∀ a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A),
        a ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = 𝟙 _ →
        ∃ p : Spec (CommRingCat.of k) ⟶ (U : Scheme.{u}), p ≫ U.ι ≫ c = 𝟙 _ ∧ p ≫ ψ = a ≫ φ := by
  classical

  let L := FractionRing A
  obtain ⟨M⟩ : Nonempty (CurveModel k L) :=
    CurveModel.nonempty_of_perfectField k L (exists_transcendental_finiteDimensional k A hA)
  have : Y.IsSeparated := isSeparated_of_over y

  let ρ : A →+* M.C.functionField := (M.functionFieldEquiv : L →+* M.C.functionField).comp (algebraMap A L)
  let f₀ : Spec M.C.functionField ⟶ Y := Spec.map (CommRingCat.ofHom ρ) ≫ φ
  have hf₀ : f₀ ≫ y = M.C.fromSpecStalk (genericPoint M.C) ≫ M.toBase := by
    rw [fromSpecStalk_comp_eq]
    simp only [f₀, Category.assoc, hφ, ← Spec.map_comp]
    congr 1
    ext a
    change M.functionFieldEquiv (algebraMap A L (algebraMap k A a)) = baseToFunctionField M.toBase a
    rw [← IsScalarTower.algebraMap_apply, M.functionFieldEquiv_algebraMap]
  let f₁ : M.C.PartialMap Y := Scheme.PartialMap.ofFromSpecStalk M.toBase y f₀ hf₀
  have hf₁ : f₁.hom ≫ y = f₁.domain.ι ≫ M.toBase := Scheme.PartialMap.ofFromSpecStalk_comp _ _ _ _
  have hη : genericPoint M.C ∈ f₁.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
  have hf₁η : f₁.fromSpecStalkOfMem hη = f₀ :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk _ _ _ _
  let r : M.C ⤏ Y := f₁.toRationalMap
  let U : M.C.Opens := r.toPartialMap.domain
  let ψ : (U : Scheme.{u}) ⟶ Y := r.toPartialMap.hom

  have hψ : ψ ≫ y = U.ι ≫ M.toBase := by
    have hle : f₁.domain ≤ U := f₁.le_domain_toRationalMap
    have : IsDominant (M.C.homOfLE hle) := Opens.isDominant_homOfLE f₁.dense_domain hle
    have : IsReduced (U : Scheme.{u}) := isReduced_of_isOpenImmersion U.ι
    apply ext_of_isDominant (M.C.homOfLE hle)
    have key : M.C.homOfLE hle ≫ ψ = f₁.hom := by
      have := f₁.toPartialMap_toRationalMap_restrict
      rwa [Scheme.PartialMap.restrict_hom] at this
    rw [reassoc_of% key, hf₁, Scheme.homOfLE_ι_assoc]
  refine ⟨M.C, M.toBase, inferInstance, inferInstance, inferInstance, U, ψ, hψ, ?_⟩

  intro a ha
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let 𝔪pt : Spec (CommRingCat.of A) := a (IsLocalRing.closedPoint k)
  have h𝔪 : 𝔪pt.asIdeal.IsMaximal := by
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    exact ((pointEquivClosedPoint (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ⟨a, ha⟩).2
  have h𝔪0 : 𝔪pt.asIdeal ≠ ⊥ := by
    intro hbot
    have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim A := by rw [hA]
    rw [ringKrullDim, Order.one_le_krullDim_iff] at h1
    obtain ⟨p, q, hpq⟩ := h1
    have hp : p.asIdeal = ⊥ := by
      have := h𝔪.eq_of_le p.isPrime.ne_top (hbot ▸ bot_le)
      rw [← this, hbot]
    have hq : q.asIdeal = ⊥ := by
      have := h𝔪.eq_of_le q.isPrime.ne_top (hbot ▸ bot_le)
      rw [← this, hbot]
    exact (ne_of_lt hpq) (PrimeSpectrum.ext (hp.trans hq.symm))

  obtain ⟨P, hAP, hmP⟩ := exists_place_le_and_subset_nonunits M A
    (IsFractionRing.injective A L) 𝔪pt.asIdeal h𝔪0
  obtain ⟨x, hxP⟩ := M.placeOfPoint_bijective.2 P
  let gx : M.C.presheaf.stalk x.1 →+* L :=
    (M.functionFieldEquiv.symm : M.C.functionField →+* L).comp
      (algebraMap (M.C.presheaf.stalk x.1) M.C.functionField)
  have hgx : Function.Injective gx :=
    M.functionFieldEquiv.symm.injective.comp (IsFractionRing.injective (M.C.presheaf.stalk x.1) M.C.functionField)
  have hst : gx.range = P.toValuationSubring.toSubring := by
    have := M.range_stalk_eq x
    rw [hxP] at this
    exact this
  have hAr : ∀ a' : A, algebraMap A L a' ∈ gx.range := fun a' => by rw [hst]; exact hAP a'
  have hVr : ∀ s, gx s ∈ P.toValuationSubring := fun s => by
    have : gx s ∈ gx.range := ⟨s, rfl⟩
    rw [hst] at this
    exact this

  let eg : M.C.presheaf.stalk x.1 ≃+* gx.range := RingEquiv.ofBijective gx.rangeRestrict
    ⟨fun s t h => hgx (congrArg Subtype.val h), gx.rangeRestrict_surjective⟩
  let α : A →+* M.C.presheaf.stalk x.1 :=
    eg.symm.toRingHom.comp ((algebraMap A L).codRestrict gx.range hAr)
  have hα : ∀ a' : A, gx (α a') = algebraMap A L a' := fun a' => by
    have h1 : eg (eg.symm ((algebraMap A L).codRestrict gx.range hAr a')) =
        (algebraMap A L).codRestrict gx.range hAr a' := eg.apply_symm_apply _
    exact congrArg Subtype.val h1

  have hcomap : Ideal.comap α (IsLocalRing.maximalIdeal _) = 𝔪pt.asIdeal := by
    symm
    refine h𝔪.eq_of_le (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top) ?_
    intro m hm
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    let gV : M.C.presheaf.stalk x.1 →+* P.toValuationSubring :=
      gx.codRestrict P.toValuationSubring.toSubring hVr
    have hu' : IsUnit (gV (α m)) := hu.map gV
    have hnon : (gV (α m) : L) ∈ P.toValuationSubring.nonunits := by
      change gx (α m) ∈ _
      rw [hα]
      exact hmP m hm
    rw [ValuationSubring.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal] at hnon
    exact hnon hu'

  let lx : Spec (M.C.presheaf.stalk x.1) ⟶ Y := Spec.map (CommRingCat.ofHom α) ≫ φ
  have hgerm : ∀ t : k, gx ((M.C.presheaf.germ ⊤ x.1 trivial).hom
      (M.toBase.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom t))) = algebraMap k L t := by
    intro t
    change M.functionFieldEquiv.symm (algebraMap _ M.C.functionField ((M.C.presheaf.germ ⊤ x.1 trivial).hom _)) = _
    have h1 : algebraMap (M.C.presheaf.stalk x.1) M.C.functionField
        ((M.C.presheaf.germ ⊤ x.1 trivial).hom
          (M.toBase.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom t))) =
        baseToFunctionField M.toBase t := by
      change (CommRingCat.ofHom (algebraMap (M.C.presheaf.stalk x.1) M.C.functionField)).hom
        ((M.C.presheaf.germ ⊤ x.1 trivial).hom _) = _
      rw [ofHom_algebraMap_stalk_functionField, ← CommRingCat.comp_apply,
        TopCat.Presheaf.germ_stalkSpecializes]
      rfl
    rw [h1, ← M.functionFieldEquiv_algebraMap, RingEquiv.symm_apply_apply]
  have hlx : lx ≫ y = M.C.fromSpecStalk x.1 ≫ M.toBase := by
    simp only [lx, Category.assoc, hφ, ← Spec.map_comp, fromSpecStalk_comp_eq]
    congr 1
    ext t
    apply hgx
    change gx (α (algebraMap k A t)) = gx ((M.C.presheaf.germ ⊤ x.1 trivial).hom
      (M.toBase.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom t)))
    rw [hα, hgerm, ← IsScalarTower.algebraMap_apply]

  let g₁ : M.C.PartialMap Y := Scheme.PartialMap.ofFromSpecStalk M.toBase y lx hlx
  have hxg₁ : x.1 ∈ g₁.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
  have hg₁x : g₁.fromSpecStalkOfMem hxg₁ = lx :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk _ _ _ _
  have hg₁r : g₁.toRationalMap = r := by
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.RationalMap.fromFunctionField_toRationalMap,
      partialMap_fromFunctionField_eq_of_mem g₁ hxg₁, hg₁x,
      partialMap_fromFunctionField_eq_of_mem f₁ hη, hf₁η]
    have hspec : M.C.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint M.C)) = 𝟙 _ :=
      TopCat.Presheaf.stalkSpecializes_refl _ _
    simp only [lx, f₀, ← Category.assoc, ← Spec.map_comp]
    congr 2
    rw [hspec, Category.comp_id]
    ext a'
    apply M.functionFieldEquiv.symm.injective
    change M.functionFieldEquiv.symm ((M.C.presheaf.stalkSpecializes (genericPoint_specializes x.1)).hom (α a')) =
      M.functionFieldEquiv.symm (M.functionFieldEquiv (algebraMap A L a'))
    rw [RingEquiv.symm_apply_apply, ← hα a', ← ofHom_algebraMap_stalk_functionField]
    rfl
  have hxU : x.1 ∈ U := by
    have : x.1 ∈ g₁.toRationalMap.domain := g₁.le_domain_toRationalMap hxg₁
    rw [hg₁r] at this
    exact this

  have hψx : ψ ⟨x.1, hxU⟩ = φ 𝔪pt := by
    have key : ∀ (r' : M.C ⤏ Y) (hr : g₁.toRationalMap = r') (h : g₁.domain ≤ r'.toPartialMap.domain),
        M.C.homOfLE h ≫ r'.toPartialMap.hom = g₁.hom := by
      rintro _ rfl h
      have := g₁.toPartialMap_toRationalMap_restrict
      rwa [Scheme.PartialMap.restrict_hom] at this
    have hle : g₁.domain ≤ U := fun z hz => by
      have : z ∈ g₁.toRationalMap.domain := g₁.le_domain_toRationalMap hz
      rw [hg₁r] at this
      exact this
    have h1 : ψ ⟨x.1, hxU⟩ = (M.C.homOfLE hle ≫ ψ) ⟨x.1, hxg₁⟩ := by
      rw [Scheme.Hom.comp_apply, Scheme.homOfLE_apply']
    have h2' : g₁.domain.ι (g₁.domain.fromSpecStalkOfMem x.1 hxg₁ (IsLocalRing.closedPoint _)) = x.1 := by
      rw [← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.fromSpecStalk_closedPoint]
    have h2 : (⟨x.1, hxg₁⟩ : g₁.domain) =
        g₁.domain.fromSpecStalkOfMem x.1 hxg₁ (IsLocalRing.closedPoint _) := by
      apply Subtype.ext
      rw [Scheme.Opens.ι_apply] at h2'
      exact h2'.symm
    rw [h1, key r hg₁r hle, h2, ← Scheme.Hom.comp_apply]
    change (g₁.fromSpecStalkOfMem hxg₁) _ = _
    rw [hg₁x, Scheme.Hom.comp_apply]
    congr 1
    rw [Spec.map_apply]
    apply PrimeSpectrum.ext
    exact hcomap

  have hxcl : IsClosed ({(⟨x.1, hxU⟩ : U)} : Set U) := isClosed_singleton_opens U x.1 hxU x.2
  refine ⟨pointOfClosedPoint (U.ι ≫ M.toBase) ⟨x.1, hxU⟩ hxcl, pointOfClosedPoint_comp _ _ _, ?_⟩
  have hφy : (a ≫ φ) ≫ y = 𝟙 _ := by rw [Category.assoc, hφ, ha]
  apply ext_of_apply_closedPoint_eq y _ hφy
  · rw [Scheme.Hom.comp_apply, pointOfClosedPoint_apply, hψx, Scheme.Hom.comp_apply]
  · rw [Category.assoc, hψ, pointOfClosedPoint_comp]

end Main

end NormalizationOpenCurve

end

end S_AlgebraicGeometry_exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace OpenCurveConnectedness

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))

def CurveStable (S : Set (Spec (CommRingCat.of k) ⟶ Y)) : Prop :=
  ∀ (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [IsIntegral C] (U : C.Opens) (ψ : (U : Scheme.{u}) ⟶ Y),
    ψ ≫ y = U.ι ≫ c →
    ∀ p q : Spec (CommRingCat.of k) ⟶ (U : Scheme.{u}), p ≫ U.ι ≫ c = 𝟙 _ → q ≫ U.ι ≫ c = 𝟙 _ →
      p ≫ ψ ∈ S → q ≫ ψ ∈ S

section Link

variable {U : Y.Opens} (hU : IsAffineOpen U)

open FermatProofs.S_AlgebraicGeometry_mem_of_isProper_of_forall_smoothProperCurve_mem.ProperCurveConnectedness (algHomK algK finiteType_algK isClosed_pt pt spec_map_algHomK)
include hU in

theorem link [IsSeparated y] [LocallyOfFiniteType y] [IsIntegral Y]
    (S : Set (Spec (CommRingCat.of k) ⟶ Y)) (hS : CurveStable y S)
    (p q : Spec (CommRingCat.of k) ⟶ Y) (hp : p ≫ y = 𝟙 _) (hq : q ≫ y = 𝟙 _)
    (hpU : pt p ∈ U) (hqU : pt q ∈ U) (hpS : p ∈ S) : q ∈ S := by
  classical
  by_cases hpq : pt p = pt q
  · have : p = q := ext_of_apply_closedPoint_eq y hp hq hpq
    exact this ▸ hpS
  let : Algebra k Γ(Y, U) := algK y hU
  have : Algebra.FiniteType k Γ(Y, U) := finiteType_algK y hU
  have : Nonempty U := ⟨⟨pt p, hpU⟩⟩

  set 𝔪p : Ideal Γ(Y, U) := (hU.primeIdealOf ⟨pt p, hpU⟩).asIdeal with h𝔪p
  set 𝔪q : Ideal Γ(Y, U) := (hU.primeIdealOf ⟨pt q, hqU⟩).asIdeal with h𝔪q
  have hmp : 𝔪p.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨pt p, hpU⟩ (isClosed_pt y p hp)
  have hmq : 𝔪q.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨pt q, hqU⟩ (isClosed_pt y q hq)
  have hne : 𝔪p ≠ 𝔪q := by
    intro h
    apply hpq
    have h' : hU.primeIdealOf ⟨pt p, hpU⟩ = hU.primeIdealOf ⟨pt q, hqU⟩ := PrimeSpectrum.ext h
    have := hU.fromSpec_primeIdealOf ⟨pt p, hpU⟩
    rw [h', hU.fromSpec_primeIdealOf] at this
    exact this.symm

  have hbot : (⊥ : Ideal Γ(Y, U)) ≠ 𝔪p := by
    intro hb
    have hbm : (⊥ : Ideal Γ(Y, U)).IsMaximal := hb ▸ hmp
    have h1 : 𝔪q = ⊥ := (hbm.eq_of_le hmq.ne_top bot_le).symm
    exact hne (hb.symm.trans h1.symm)
  have hdim : 1 ≤ ringKrullDim Γ(Y, U) := by
    rw [ringKrullDim, Order.one_le_krullDim_iff]
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, hU.primeIdealOf ⟨pt p, hpU⟩, ?_⟩
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    exact lt_of_le_of_ne bot_le hbot
  obtain ⟨P, hP, hP0, hP1, hdimP⟩ :=
    Ideal.exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one k hdim 𝔪p 𝔪q
  have := hP

  set B : Type u := Γ(Y, U) ⧸ P with hB
  let mkHom : Γ(Y, U) ⟶ CommRingCat.of B := CommRingCat.ofHom (Ideal.Quotient.mk P)
  let φ : Spec (CommRingCat.of B) ⟶ Y := Spec.map mkHom ≫ hU.fromSpec
  have halg : CommRingCat.ofHom (algebraMap k B) = algHomK y hU ≫ mkHom := by
    ext r; rfl
  have hφ : φ ≫ y = Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    rw [halg, Spec.map_comp]
    simp only [φ, Category.assoc, spec_map_algHomK]
  obtain ⟨C, c, _, _, _, V, ψ, hψ, hpts⟩ :=
    exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one y B hdimP φ hφ
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

  have key : ∀ (r : Spec (CommRingCat.of k) ⟶ Y) (hr : r ≫ y = 𝟙 _) (hrU : pt r ∈ U),
      P ≤ (hU.primeIdealOf ⟨pt r, hrU⟩).asIdeal →
      ∃ a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of B),
        a ≫ Spec.map (CommRingCat.ofHom (algebraMap k B)) = 𝟙 _ ∧ a ≫ φ = r := by
    intro r hr hrU hPr
    set 𝔪 : Ideal Γ(Y, U) := (hU.primeIdealOf ⟨pt r, hrU⟩).asIdeal with h𝔪
    have hmr : 𝔪.IsMaximal :=
      hU.primeIdealOf_isMaximal_of_isClosed ⟨pt r, hrU⟩ (isClosed_pt y r hr)
    have hker : RingHom.ker (Ideal.Quotient.mk P) ≤ 𝔪 := by rw [Ideal.mk_ker]; exact hPr
    have hprime : (𝔪.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    have hmax : (𝔪.map (Ideal.Quotient.mk P)).IsMaximal := by
      rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk P)
        Ideal.Quotient.mk_surjective hmr with h | h
      · exact absurd h hprime.ne_top
      · exact h
    let xB : Spec (CommRingCat.of B) := ⟨𝔪.map (Ideal.Quotient.mk P), hprime⟩
    have hxB : IsClosed ({xB} : Set (Spec (CommRingCat.of B))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal xB).mpr hmax
    have hcomap : Spec.map mkHom xB = hU.primeIdealOf ⟨pt r, hrU⟩ := by
      rw [Spec.map_apply]
      apply PrimeSpectrum.ext
      change Ideal.comap (Ideal.Quotient.mk P) (𝔪.map (Ideal.Quotient.mk P)) = 𝔪
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, sup_eq_left]
      rw [← RingHom.ker_eq_comap_bot]; exact hker
    refine ⟨pointOfClosedPoint _ xB hxB, pointOfClosedPoint_comp _ _ _, ?_⟩
    apply ext_of_apply_closedPoint_eq y _ hr
    · change φ (pointOfClosedPoint _ xB hxB (IsLocalRing.closedPoint k)) = pt r
      rw [pointOfClosedPoint_apply]
      change hU.fromSpec (Spec.map mkHom xB) = pt r
      rw [hcomap, hU.fromSpec_primeIdealOf]
    · rw [Category.assoc, hφ, pointOfClosedPoint_comp]
  obtain ⟨ap, hap, hapφ⟩ := key p hp hpU hP0
  obtain ⟨aq, haq, haqφ⟩ := key q hq hqU hP1
  obtain ⟨cp, hcp, hcpψ⟩ := hpts ap hap
  obtain ⟨cq, hcq, hcqψ⟩ := hpts aq haq
  have h1 : cp ≫ ψ ∈ S := by rw [hcpψ, hapφ]; exact hpS
  have h2 := hS C c V ψ hψ cp cq hcp hcq h1
  rwa [hcqψ, haqφ] at h2

end Link

open FermatProofs.S_AlgebraicGeometry_mem_of_isProper_of_forall_smoothProperCurve_mem.ProperCurveConnectedness (pt)
theorem main [IsSeparated y] [LocallyOfFiniteType y] [IsIntegral Y]
    (S : Set (Spec (CommRingCat.of k) ⟶ Y))
    (y₀ : Spec (CommRingCat.of k) ⟶ Y) (hy₀ : y₀ ≫ y = 𝟙 _) (h₀ : y₀ ∈ S)
    (hS : CurveStable y S)
    (y₁ : Spec (CommRingCat.of k) ⟶ Y) (hy₁ : y₁ ≫ y = 𝟙 _) : y₁ ∈ S := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace y

  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hx₀, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pt y₀)) isOpen_univ
  obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hx₁, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pt y₁)) isOpen_univ

  have hne : ((U₀ : Set Y) ∩ (U₁ : Set Y)).Nonempty :=
    nonempty_preirreducible_inter U₀.isOpen U₁.isOpen ⟨_, hx₀⟩ ⟨_, hx₁⟩
  obtain ⟨w, ⟨hw₀, hw₁⟩, hw⟩ :=
    nonempty_inter_closedPoints hne (U₀.isOpen.inter U₁.isOpen).isLocallyClosed
  set yw : Spec (CommRingCat.of k) ⟶ Y := pointOfClosedPoint y w hw with hyw_def
  have hyw : yw ≫ y = 𝟙 _ := pointOfClosedPoint_comp y w hw
  have hptw : pt yw = w := pointOfClosedPoint_apply y w hw _
  have hwS : yw ∈ S := link y hU₀ S hS y₀ yw hy₀ hyw hx₀ (hptw ▸ hw₀) h₀
  exact link y hU₁ S hS yw y₁ hyw hy₁ (hptw ▸ hw₁) hx₁ hwS

end OpenCurveConnectedness

open OpenCurveConnectedness in
theorem _root_.AlgebraicGeometry.mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated y] [LocallyOfFiniteType y] [IsIntegral Y]
    (S : Set (Spec (CommRingCat.of k) ⟶ Y))
    (y₀ : Spec (CommRingCat.of k) ⟶ Y) (hy₀ : y₀ ≫ y = 𝟙 _) (h₀ : y₀ ∈ S)
    (hS : ∀ (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) [IsProper c]
      [SmoothOfRelativeDimension 1 c] [IsIntegral C] (U : C.Opens) (ψ : (U : Scheme.{u}) ⟶ Y),
      ψ ≫ y = U.ι ≫ c →
      ∀ p q : Spec (CommRingCat.of k) ⟶ (U : Scheme.{u}), p ≫ U.ι ≫ c = 𝟙 _ → q ≫ U.ι ≫ c = 𝟙 _ →
        p ≫ ψ ∈ S → q ≫ ψ ∈ S)
    (y₁ : Spec (CommRingCat.of k) ⟶ Y) (hy₁ : y₁ ≫ y = 𝟙 _) : y₁ ∈ S :=
  OpenCurveConnectedness.main y S y₀ hy₀ h₀ hS y₁ hy₁
end S_AlgebraicGeometry_mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem
end FermatProofs
end
