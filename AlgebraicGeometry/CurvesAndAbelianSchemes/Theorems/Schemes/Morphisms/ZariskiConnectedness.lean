import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.FormalGeometry.FormalFunctions.StructureSheafCoboundaries
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertScheme.FlatClosedSubschemeGluing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.GlobalSectionsEquivH0
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.InternalHomGluing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.BijectiveBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.FiniteOfProper
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.ProperFlatNoetherianLocal
section
namespace FermatProofs.S_AlgebraicGeometry_exists_appTop_pullback_map_eq_appTop_pullback_fst_of_isProper
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero
attribute [-instance] ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

noncomputable section

namespace SchemeMorphismLemmas

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (p : X ⟶ Spec A)


private noncomputable def _root_.SchemeMorphismLemmas.alg (U : X.Opens) : A →+* Γ(X, U) :=
  (p.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso A).inv.hom

p2m_export "SchemeMorphismLemmas" "alg"

open FermatProofs.S_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isAdicComplete.GlobalSectionsDegreeZero (XI pI)
noncomputable def φ (I : Ideal A) : A ⧸ I →+* Γ(XI p I, ⊤) :=
  ((pI p I).appTop).hom.comp (Scheme.ΓSpecIso (.of (A ⧸ I))).inv.hom

lemma alg_map {U V : X.Opens} (i : V ≤ U) (a : A) :
    X.presheaf.map (homOfLE i).op (alg p U a) = alg p V a := by
  simp only [alg, RingHom.coe_comp, Function.comp_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

lemma appLE_congr_hom {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) (U : Z.Opens) (V : Y.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h; rfl

open FermatProofs.S_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isAdicComplete.GlobalSectionsDegreeZero (quot ι)
open FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange (appLE_top_top)
lemma ker_ι_app (I : Ideal A) {U : X.Opens} (hU : IsAffineOpen U) :
    RingHom.ker ((ι p I).app U).hom = I.map (alg p U) ∧ Function.Surjective ((ι p I).app U) := by
  have H : IsPullback (ι p I) (pI p I) p (Spec.map (quot I)) := IsPullback.of_hasPullback _ _
  have hUY : (ι p I) ⁻¹ᵁ U = (ι p I) ⁻¹ᵁ U ⊓ (pI p I) ⁻¹ᵁ ⊤ := by simp
  have h1 := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := ⊤) (UX := U) le_top le_top
    hUY (isAffineOpen_top _) (isAffineOpen_top _) hU
  have h2 := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U) le_top le_top hUY).mp h1

  have hq : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have hleg : (Spec.map (quot I)).appLE ⊤ ⊤ le_top =
      (Scheme.ΓSpecIso A).hom ≫ quot I ≫ (Scheme.ΓSpecIso (.of (A ⧸ I))).inv := by
    rw [appLE_top_top, Scheme.ΓSpecIso_inv_naturality, Iso.hom_inv_id_assoc]
  have hg : Function.Surjective ((Spec.map (quot I)).appLE ⊤ ⊤ le_top) := by
    rw [hleg]
    intro y
    obtain ⟨a, ha⟩ := hq ((Scheme.ΓSpecIso (.of (A ⧸ I))).hom y)
    refine ⟨(Scheme.ΓSpecIso A).inv a, ?_⟩
    change (Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk I
      (((Scheme.ΓSpecIso A).inv ≫ (Scheme.ΓSpecIso A).hom) a)) = y
    rw [Iso.inv_hom_id]
    change (Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk I a) = y
    rw [ha, ← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
  obtain ⟨hker, hsurj⟩ := FermatProofs.S_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isAdicComplete.FlatColonIdealPushout.ker_eq_map_and_surjective_of_isPushout h2 hg
  rw [Scheme.Hom.appLE_eq_app] at hker hsurj
  refine ⟨?_, hsurj⟩
  rw [hker, hleg]

  have : RingHom.ker ((Scheme.ΓSpecIso A).hom ≫ quot I ≫ (Scheme.ΓSpecIso (.of (A ⧸ I))).inv).hom
      = I.map (Scheme.ΓSpecIso A).inv.hom := by
    ext x
    simp only [CommRingCat.hom_comp, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply]
    constructor
    · intro hx
      have hx' : (quot I) ((Scheme.ΓSpecIso A).hom x) = 0 := by
        have := congrArg (Scheme.ΓSpecIso (.of (A ⧸ I))).hom hx
        rwa [← CommRingCat.comp_apply, Iso.inv_hom_id, map_zero] at this
      have hmem : (Scheme.ΓSpecIso A).hom x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx'
      have : x = (Scheme.ΓSpecIso A).inv ((Scheme.ΓSpecIso A).hom x) := by
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
      rw [this]
      exact Ideal.mem_map_of_mem _ hmem
    · intro hx
      have hx2 : (Scheme.ΓSpecIso A).hom x ∈ I := by
        have := Ideal.mem_map_of_mem (Scheme.ΓSpecIso A).hom.hom hx
        rw [Ideal.map_map] at this
        have e : (Scheme.ΓSpecIso A).hom.hom.comp (Scheme.ΓSpecIso A).inv.hom = RingHom.id _ := by
          rw [← CommRingCat.hom_comp, Iso.inv_hom_id]; rfl
        rwa [e, Ideal.map_id] at this
      change (Scheme.ΓSpecIso (.of (A ⧸ I))).inv (Ideal.Quotient.mk I ((Scheme.ΓSpecIso A).hom x)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx2, map_zero]
  rw [this, Ideal.map_map]
  rfl

def LiftsAt (I : Ideal A) (U : X.Opens) (t : Γ(XI p I, ⊤)) (c : Γ(X, U)) : Prop :=
  (ι p I).app U c = (XI p I).presheaf.map (homOfLE le_top).op t

lemma LiftsAt.exists (I : Ideal A) {U : X.Opens} (hU : IsAffineOpen U) (t : Γ(XI p I, ⊤)) :
    ∃ c, LiftsAt p I U t c :=
  (ker_ι_app p I hU).2 _

lemma LiftsAt.zero (I : Ideal A) (U : X.Opens) : LiftsAt p I U 0 0 := by
  simp [LiftsAt]

lemma LiftsAt.add {I : Ideal A} {U : X.Opens} {t t' : Γ(XI p I, ⊤)} {c c' : Γ(X, U)}
    (h : LiftsAt p I U t c) (h' : LiftsAt p I U t' c') : LiftsAt p I U (t + t') (c + c') := by
  simp only [LiftsAt, map_add] at *; rw [h, h']

lemma LiftsAt.sub {I : Ideal A} {U : X.Opens} {t t' : Γ(XI p I, ⊤)} {c c' : Γ(X, U)}
    (h : LiftsAt p I U t c) (h' : LiftsAt p I U t' c') : LiftsAt p I U (t - t') (c - c') := by
  simp only [LiftsAt, map_sub] at *; rw [h, h']

lemma LiftsAt.mul {I : Ideal A} {U : X.Opens} {t t' : Γ(XI p I, ⊤)} {c c' : Γ(X, U)}
    (h : LiftsAt p I U t c) (h' : LiftsAt p I U t' c') : LiftsAt p I U (t * t') (c * c') := by
  simp only [LiftsAt, map_mul] at *; rw [h, h']

lemma LiftsAt.sub_mem_iff {I : Ideal A} {U : X.Opens} (hU : IsAffineOpen U) {t : Γ(XI p I, ⊤)}
    {c c' : Γ(X, U)} (h : LiftsAt p I U t c) :
    LiftsAt p I U t c' ↔ c - c' ∈ I.map (alg p U) := by
  rw [← (ker_ι_app p I hU).1, RingHom.mem_ker, map_sub, sub_eq_zero]
  unfold LiftsAt at *
  rw [h]
  exact eq_comm

lemma LiftsAt.mem_iff_of_zero {I : Ideal A} {U : X.Opens} (hU : IsAffineOpen U) {c : Γ(X, U)} :
    LiftsAt p I U 0 c ↔ c ∈ I.map (alg p U) := by
  have := (LiftsAt.zero p I U).sub_mem_iff p hU (c' := c)
  rw [zero_sub, neg_mem_iff] at this
  exact this

lemma LiftsAt.restrict {I : Ideal A} {U V : X.Opens} (i : V ≤ U) {t : Γ(XI p I, ⊤)} {c : Γ(X, U)}
    (h : LiftsAt p I U t c) : LiftsAt p I V t (X.presheaf.map (homOfLE i).op c) := by
  unfold LiftsAt at *
  have := (ι p I).naturality (homOfLE i).op
  have h2 := congrArg (fun φ => φ.hom c) this
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  change (ι p I).app V (X.presheaf.map (homOfLE i).op c) = _
  rw [← CommRingCat.comp_apply, this, CommRingCat.comp_apply, h, ← CommRingCat.comp_apply,
    ← Functor.map_comp]
  rfl

lemma LiftsAt.alg (I : Ideal A) (U : X.Opens) (a : A) :
    LiftsAt p I U (φ p I (Ideal.Quotient.mk I a)) (alg p U a) := by
  unfold LiftsAt φ SchemeMorphismLemmas.alg
  simp only [RingHom.coe_comp, Function.comp_apply]

  have e1 : (ι p I).app U (p.appLE ⊤ U le_top ((Scheme.ΓSpecIso A).inv a)) =
      ((ι p I) ≫ p).appLE ⊤ ((ι p I) ⁻¹ᵁ U) le_top ((Scheme.ΓSpecIso A).inv a) := by
    rw [← Scheme.Hom.appLE_comp_appLE (ι p I) p ⊤ U ((ι p I) ⁻¹ᵁ U) le_top le_rfl,
      Scheme.Hom.appLE_eq_app, CommRingCat.comp_apply]
  have e2 : (XI p I).presheaf.map (homOfLE le_top).op
      ((pI p I).appTop ((Scheme.ΓSpecIso (.of (A ⧸ I))).inv (Ideal.Quotient.mk I a))) =
      ((pI p I) ≫ Spec.map (quot I)).appLE ⊤ ((ι p I) ⁻¹ᵁ U) le_top ((Scheme.ΓSpecIso A).inv a) := by
    rw [← Scheme.Hom.appLE_comp_appLE (pI p I) (Spec.map (quot I)) ⊤ ⊤ ((ι p I) ⁻¹ᵁ U) le_top le_top,
      appLE_top_top, CommRingCat.comp_apply]
    have := Scheme.ΓSpecIso_inv_naturality (quot I)
    have h3 := congrArg (fun φ => φ.hom a) this
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h3
    change _ = ((pI p I).appLE ⊤ ((ι p I) ⁻¹ᵁ U) le_top)
      (((Spec.map (quot I)).appTop) ((Scheme.ΓSpecIso A).inv a))
    rw [← h3]
    change _ = ((pI p I).appLE ⊤ ((ι p I) ⁻¹ᵁ U) le_top)
      ((Scheme.ΓSpecIso (.of (A ⧸ I))).inv (Ideal.Quotient.mk I a))
    simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
    rfl
  rw [e1, e2, appLE_congr_hom (f := ι p I ≫ p) (g := pI p I ≫ Spec.map (quot I)) pullback.condition]

open FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_exists_forall_comap_iota_eq_of_iSup_eq_top.IdealSheafGluing (pmap_congr)
lemma LiftsAt.of_appTop (I : Ideal A) (U : X.Opens) (a : Γ(X, ⊤)) :
    LiftsAt p I U ((ι p I).appTop a) (X.presheaf.map (homOfLE (le_top (a := U))).op a) := by
  unfold LiftsAt
  have nat := (ι p I).naturality (homOfLE (le_top (a := U))).op
  have h2 := congrArg (fun φ => φ.hom a) nat
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  change ((ι p I).app U) ((X.presheaf.map (homOfLE le_top).op) a) = _
  erw [h2]
  exact pmap_congr _ _ _

lemma LiftsAt.trans_of {I J : Ideal A} (τ : XI p J ⟶ XI p I) (hτ : τ ≫ ι p I = ι p J)
    {U : X.Opens} {t : Γ(XI p I, ⊤)} {c : Γ(X, U)}
    (h : LiftsAt p I U t c) : LiftsAt p J U (τ.appTop t) c := by
  unfold LiftsAt at *
  rw [Scheme.Hom.congr_app hτ.symm U]
  change (XI p J).presheaf.map _ (τ.app _ ((ι p I).app U c)) = _
  rw [h]
  have nat := τ.naturality (homOfLE (le_top (a := (ι p I) ⁻¹ᵁ U))).op
  have h2 : τ.app ((ι p I) ⁻¹ᵁ U) ((XI p I).presheaf.map (homOfLE le_top).op t) =
      (XI p J).presheaf.map ((Opens.map τ.base).map (homOfLE le_top)).op (τ.appTop t) := by
    rw [← CommRingCat.comp_apply, nat, CommRingCat.comp_apply]
    rfl
  rw [h2, ← CommRingCat.comp_apply, ← Functor.map_comp]
  exact pmap_congr _ _ _

lemma eq_of_forall_liftsAt_cover (I : Ideal A) {κ : Type*} (W : κ → X.Opens)
    (hcov : ⨆ k, W k = ⊤) (t t' : Γ(XI p I, ⊤))
    (h : ∀ k, ∃ c, LiftsAt p I (W k) t c ∧ LiftsAt p I (W k) t' c) : t = t' := by
  have hcov' : (⊤ : (XI p I).Opens) ≤ ⨆ k, (ι p I) ⁻¹ᵁ (W k) := by
    rw [← Scheme.Hom.preimage_iSup, hcov]
    exact le_top
  refine TopCat.Sheaf.eq_of_locally_eq' (XI p I).sheaf (fun k => (ι p I) ⁻¹ᵁ (W k))
    ⊤ (fun k => homOfLE le_top) hcov' t t' ?_
  intro k
  obtain ⟨c, hc, hc'⟩ := h k
  unfold LiftsAt at hc hc'
  exact hc.symm.trans hc'

end SchemeMorphismLemmas

end

noncomputable section

namespace SolML0C

variable {A : Type u} [CommRing A] {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A))

section H0

variable (K : P.OrderedAffineCover)

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_internalHom_d_zero_eq_zero_iff_existsUnique.HomGlueAux.Idx (single)
open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_sections_top_equiv_H0_ofModules.GlobalSectionsEquivH0 (chain1)
lemma face_edge_zero {i j : K.ι} (h : i < j) : K.face (chain1 K h) 0 = single K j :=
  _root_.FermatProofs.S_AlgebraicGeometry_finite_appTop_of_isProper_of_isNoetherianRing.ProperFiniteGlobalSections.face_edge_zero K h

lemma face_edge_one {i j : K.ι} (h : i < j) : K.face (chain1 K h) 1 = single K i :=
  _root_.FermatProofs.S_AlgebraicGeometry_finite_appTop_of_isProper_of_isNoetherianRing.ProperFiniteGlobalSections.face_edge_one K h

lemma inter_edge_le_left {i j : K.ι} (h : i < j) : K.inter (chain1 K h) ≤ K.inter (single K i) :=
  le_iInf fun _ => (K.inter_le (chain1 K h) 0).trans (le_of_eq rfl)

lemma inter_edge_le_right {i j : K.ι} (h : i < j) : K.inter (chain1 K h) ≤ K.inter (single K j) :=
  le_iInf fun _ => (K.inter_le (chain1 K h) 1).trans (le_of_eq rfl)

lemma inf_vertex_le_inter_edge {i j : K.ι} (h : i < j) :
    K.inter (single K i) ⊓ K.inter (single K j) ≤ K.inter (chain1 K h) :=
  _root_.FermatProofs.S_AlgebraicGeometry_finite_appTop_of_isProper_of_isNoetherianRing.ProperFiniteGlobalSections.inf_vertex_le_inter_edge K h

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_internalHom_d_zero_eq_zero_iff_existsUnique.HomGlueAux.Idx (U_le_inter_single)
lemma iSup_inter_vertex : (⊤ : P.Opens) ≤ ⨆ i, K.inter (single K i) := by
  rw [← K.iSup_eq_top]
  exact iSup_mono fun i => U_le_inter_single K i

end H0

end SolML0C

end

noncomputable section

namespace SolML0

open SchemeMorphismLemmas SolML0C

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
  {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_internalHom_d_zero_eq_zero_iff_existsUnique.HomGlueAux.Idx (single)
open FermatProofs.S_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isAdicComplete.GlobalSectionsDegreeZero (XI ι)
theorem _root_.AlgebraicGeometry.exists_appTop_pullback_map_eq_appTop_pullback_fst_of_isProper (n : ℕ) :
    ∃ c : ℕ, ∀ t : Γ(pullback q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + c))))), ⊤),
      ∃ a : Γ(P, ⊤),
        (pullback.map q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))
            q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + c)))))
            (𝟙 P) (Spec.map (CommRingCat.ofHom
              (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_add_right n c)))))
            (𝟙 _) (by simp) (by
              rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                Ideal.Quotient.factor_comp_mk])).appTop t =
          (pullback.fst q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))).appTop a := by
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace q
  have : IsAffineHom (pullback.diagonal (terminal.from P)) := by
    have : IsSeparated (terminal.from P) := by rw [← terminal.comp_from q]; infer_instance
    infer_instance
  let K := FermatProofs.S_AlgebraicGeometry_finite_appTop_of_isProper_of_isNoetherianRing.ProperFiniteGlobalSections.cover P
  obtain ⟨c, hc⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_d_eq_d_of_forall_d_mem_pow_of_isProper I q K n
  refine ⟨c, fun t => ?_⟩

  set τ : XI (A := CommRingCat.of A) q (I ^ n) ⟶ XI (A := CommRingCat.of A) q (I ^ (n + c)) :=
    pullback.map q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))
      q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + c)))))
      (𝟙 P) (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_add_right n c)))))
      (𝟙 _) (by simp) (by
        rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          Ideal.Quotient.factor_comp_mk]) with hτdef
  have hτ : τ ≫ ι (A := CommRingCat.of A) q (I ^ (n + c)) = ι (A := CommRingCat.of A) q (I ^ n) := by
    rw [hτdef, ι, pullback.lift_fst, Category.comp_id]

  have isAffineOpen_coverInter : ∀ {i : ℕ} (s : K.Idx i), IsAffineOpen (K.inter s) := fun s =>
    IsAffineOpen.iInf fun j => K.isAffineOpen (s.1 j)

  choose w hw using fun s : K.Idx 0 => LiftsAt.exists (A := CommRingCat.of A) q (I ^ (n + c)) (isAffineOpen_coverInter s) t

  have hz : ∀ e : K.Idx 1, (OModulePresheaf.unit q).d K 0 w e ∈
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ q.appLE ⊤ (K.inter e) le_top).hom
        (I ^ (n + c)) := by
    intro e
    have h0 := (hw (K.face e 0)).restrict (A := CommRingCat.of A) q (K.inter_le_inter_face e 0)
    have h1 := (hw (K.face e 1)).restrict (A := CommRingCat.of A) q (K.inter_le_inter_face e 1)
    have h01 := h0.sub (A := CommRingCat.of A) q h1
    rw [sub_self] at h01
    have hmem := (LiftsAt.mem_iff_of_zero (A := CommRingCat.of A) q (isAffineOpen_coverInter e)).mp h01
    have hd : (OModulePresheaf.unit q).d K 0 w e =
        P.presheaf.map (homOfLE (K.inter_le_inter_face e 0)).op (w (K.face e 0)) -
          P.presheaf.map (homOfLE (K.inter_le_inter_face e 1)).op (w (K.face e 1)) := by
      rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
        OModulePresheaf.unit_res_apply, sub_eq_add_neg]
      rfl
    rw [hd]
    exact hmem
  obtain ⟨w', hw'mem, hdw'⟩ := hc w hz

  let wc : (OModulePresheaf.unit q).cochain K 0 := w
  have hdv : (OModulePresheaf.unit q).d K 0 (wc - w') = 0 := by rw [map_sub, hdw', sub_self]
  obtain ⟨a, ha⟩ := FermatProofs.S_AlgebraicGeometry_finite_appTop_of_isProper_of_isNoetherianRing.ProperFiniteGlobalSections.toCochain_surjective q K (wc - w') hdv
  refine ⟨a, ?_⟩

  have hcov : ⨆ i, K.inter (single K i) = ⊤ := top_le_iff.mp (SolML0C.iSup_inter_vertex K)
  apply eq_of_forall_liftsAt_cover (A := CommRingCat.of A) q (I ^ n)
    (fun i => K.inter (single K i)) hcov
  intro i
  refine ⟨w (single K i), (hw _).trans_of (A := CommRingCat.of A) q τ hτ, ?_⟩
  have h1 := LiftsAt.of_appTop (A := CommRingCat.of A) q (I ^ n) (K.inter (single K i)) a
  have hres : P.presheaf.map (homOfLE le_top).op a =
      w (single K i) - (show Γ(P, K.inter (single K i)) from w' (single K i)) :=
    congr_fun ha (single K i)
  rw [hres] at h1
  refine (h1.sub_mem_iff (A := CommRingCat.of A) q (isAffineOpen_coverInter _)).mpr ?_
  rw [sub_sub_cancel_left]
  exact neg_mem (hw'mem _)

end SolML0

end

end S_AlgebraicGeometry_exists_appTop_pullback_map_eq_appTop_pullback_fst_of_isProper
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_isPreconnected_preimage_closedPoint_of_isProper_of_bijective_appTop
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

noncomputable section

namespace SolZ1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing TopologicalSpace Opposite

section Glue

variable {Y : Scheme.{u}} (U V : Y.Opens) (hcov : U ⊔ V = ⊤) (hdisj : U ⊓ V = ⊥)

include hcov hdisj in
lemma exists_section_eq_one_eq_zero :
    ∃ e : Γ(Y, ⊤), Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op e = 1 ∧
      Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op e = 0 := by
  let W : Bool → Y.Opens := fun b => cond b U V
  let sf : ∀ b : Bool, Γ(Y, W b) := fun b => Bool.rec (motive := fun b => Γ(Y, W b)) 0 1 b
  have hcover : (⊤ : Y.Opens) ≤ iSup W := by
    rw [← hcov]
    exact sup_le (le_iSup W true) (le_iSup W false)
  have hsub : ∀ b b' : Bool, b ≠ b' → Subsingleton Γ(Y, W b ⊓ W b') := by
    intro b b' hbb'
    have h0 : W b ⊓ W b' = ⊥ := by
      cases b <;> cases b' <;> simp_all [W, inf_comm]
    exact CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty h0)
  have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf W sf := by
    intro b b'
    by_cases hbb' : b = b'
    · subst hbb'; rfl
    · have := hsub b b' hbb'
      exact Subsingleton.elim _ _
  obtain ⟨e, he, -⟩ := Y.sheaf.existsUnique_gluing' W ⊤ (fun b => homOfLE le_top) hcover sf hcompat
  exact ⟨e, he true, he false⟩

end Glue

section Main

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]

abbrev ιk (A : Type u) [CommRing A] [IsLocalRing A] (k : ℕ) :
    Spec (CommRingCat.of (A ⧸ maximalIdeal A ^ k)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A ^ k)))

abbrev Pk (k : ℕ) : Scheme.{u} := pullback q (ιk A k)

abbrev jk (k : ℕ) : Pk q k ⟶ P := pullback.fst q (ιk A k)

lemma range_ιk (k : ℕ) (hk : k ≠ 0) : Set.range (ιk A k) = {closedPoint A} := by
  have h1 : Set.range (ιk A k) =
      PrimeSpectrum.zeroLocus (RingHom.ker (Ideal.Quotient.mk (maximalIdeal A ^ k)) : Set A) := by
    rw [← _root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective]
    rfl
  rw [h1, Ideal.mk_ker, PrimeSpectrum.zeroLocus_pow _ hk]
  ext p
  simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  constructor
  · intro h
    exact PrimeSpectrum.ext ((IsLocalRing.le_maximalIdeal p.2.ne_top).antisymm h)
  · rintro rfl; exact le_rfl

lemma range_thickening_eq_closedFibre (k : ℕ) (hk : k ≠ 0) : Set.range (jk q k) = q ⁻¹' {closedPoint A} := by
  rw [Scheme.Pullback.range_fst, range_ιk k hk]

lemma basicOpen_eq_of_res {Y : Scheme.{u}} (U V : Y.Opens) (hcov : U ⊔ V = ⊤) (e : Γ(Y, ⊤))
    (heU : Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op e = 1)
    (heV : Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op e = 0) : Y.basicOpen e = U := by
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.mem_basicOpen_top]
  constructor
  · intro hunit
    by_contra hxU
    have hxV : x ∈ V := by
      have : x ∈ (U ⊔ V : Y.Opens) := by rw [hcov]; trivial
      exact (Opens.mem_sup.mp this).resolve_left hxU
    have hgerm : Y.presheaf.germ ⊤ x trivial e = 0 := by
      rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (le_top : V ≤ ⊤)) x hxV, heV, map_zero]
    rw [hgerm] at hunit
    exact not_isUnit_zero hunit
  · intro hxU
    rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (le_top : U ≤ ⊤)) x hxU, heU, map_one]
    exact isUnit_one

theorem _root_.AlgebraicGeometry.isPreconnected_preimage_closedPoint_of_isProper_of_bijective_appTop (hq : Function.Bijective q.appTop) : _root_.IsPreconnected (q ⁻¹' {closedPoint A}) := by
  by_contra hnot
  simp only [_root_.IsPreconnected, not_forall, exists_prop, Set.not_nonempty_iff_eq_empty] at hnot
  obtain ⟨u, v, hu, hv, hsub, hsu, hsv, huv⟩ := hnot
  obtain ⟨c, hc⟩ := AlgebraicGeometry.exists_appTop_pullback_map_eq_appTop_pullback_fst_of_isProper
    (maximalIdeal A) q 1

  let τ : Pk q 1 ⟶ Pk q (1 + c) :=
    pullback.map q (ιk A 1) q (ιk A (1 + c)) (𝟙 P) (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_add_right 1 c)))))
      (𝟙 _) (by simp) (by
        rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          Ideal.Quotient.factor_comp_mk])
  have hτ : τ ≫ jk q (1 + c) = jk q 1 := by
    simp only [τ, pullback.lift_fst, Category.comp_id]

  let U' : (Pk q (1 + c)).Opens := jk q (1 + c) ⁻¹ᵁ ⟨u, hu⟩
  let V' : (Pk q (1 + c)).Opens := jk q (1 + c) ⁻¹ᵁ ⟨v, hv⟩
  have hrange := range_thickening_eq_closedFibre q (1 + c) (by omega)
  have hcov' : U' ⊔ V' = ⊤ := by
    apply top_le_iff.mp
    intro y _
    have hy : jk q (1 + c) y ∈ q ⁻¹' {closedPoint A} := by rw [← hrange]; exact ⟨y, rfl⟩
    rcases hsub hy with h | h
    · exact Opens.mem_sup.mpr (Or.inl h)
    · exact Opens.mem_sup.mpr (Or.inr h)
  have hdisj' : U' ⊓ V' = ⊥ := by
    apply le_bot_iff.mp
    rintro y ⟨hyu, hyv⟩
    have hy : jk q (1 + c) y ∈ q ⁻¹' {closedPoint A} := by rw [← hrange]; exact ⟨y, rfl⟩
    have : jk q (1 + c) y ∈ q ⁻¹' {closedPoint A} ∩ (u ∩ v) := ⟨hy, hyu, hyv⟩
    rw [huv] at this
    exact this
  obtain ⟨e, heU, heV⟩ := exists_section_eq_one_eq_zero U' V' hcov' hdisj'
  have hbasic : (Pk q (1 + c)).basicOpen e = U' := basicOpen_eq_of_res U' V' hcov' e heU heV

  obtain ⟨a, ha⟩ := hc e
  change τ.appTop e = (jk q 1).appTop a at ha
  have hb1 : (Pk q 1).basicOpen ((jk q 1).appTop a) = jk q 1 ⁻¹ᵁ ⟨u, hu⟩ := by
    rw [← ha, ← Scheme.preimage_basicOpen_top, hbasic]
    show (τ ≫ jk q (1 + c)) ⁻¹ᵁ ⟨u, hu⟩ = _
    rw [hτ]

  obtain ⟨b, rfl⟩ := hq.2 a
  have hrange1 := range_thickening_eq_closedFibre q 1 one_ne_zero
  by_cases hbu : IsUnit b
  ·
    have htop : jk q 1 ⁻¹ᵁ ⟨u, hu⟩ = ⊤ := by
      rw [← hb1]
      exact Scheme.basicOpen_of_isUnit _ ((hbu.map q.appTop.hom).map (jk q 1).appTop.hom)
    obtain ⟨x, hxS, hxv⟩ := hsv
    obtain ⟨y, rfl⟩ : x ∈ Set.range (jk q 1) := by rw [hrange1]; exact hxS
    have hyu : y ∈ jk q 1 ⁻¹ᵁ ⟨u, hu⟩ := by rw [htop]; trivial
    have : jk q 1 y ∈ q ⁻¹' {closedPoint A} ∩ (u ∩ v) := ⟨hxS, hyu, hxv⟩
    rw [huv] at this
    exact this
  ·
    have hb0 : (ιk A 1).appTop b = 0 := by
      have hnat := Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A ^ 1)))
      have h1 : (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ maximalIdeal A ^ 1))).hom
          ((ιk A 1).appTop b) = Ideal.Quotient.mk (maximalIdeal A ^ 1)
            ((Scheme.ΓSpecIso (CommRingCat.of A)).hom b) := by
        have := congrArg (fun g => (CommRingCat.Hom.hom g) b) hnat
        simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
          CommRingCat.hom_ofHom] at this
        exact this
      have h2 : Ideal.Quotient.mk (maximalIdeal A ^ 1)
          ((Scheme.ΓSpecIso (CommRingCat.of A)).hom b) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu'
        exact hbu (by simpa using hu'.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)
      rw [h2] at h1
      exact (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ maximalIdeal A ^ 1))).commRingCatIsoToRingEquiv.injective
        (h1.trans (map_zero _).symm)
    have hzero : (jk q 1).appTop (q.appTop b) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.condition, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, hb0, map_zero]
    have hbot : jk q 1 ⁻¹ᵁ ⟨u, hu⟩ = ⊥ := by
      rw [← hb1, hzero, Scheme.basicOpen_zero]
    obtain ⟨x, hxS, hxu⟩ := hsu
    obtain ⟨y, rfl⟩ : x ∈ Set.range (jk q 1) := by rw [hrange1]; exact hxS
    have hyu : y ∈ jk q 1 ⁻¹ᵁ ⟨u, hu⟩ := hxu
    rw [hbot] at hyu
    exact hyu

end Main

end SolZ1

end

end S_AlgebraicGeometry_isPreconnected_preimage_closedPoint_of_isProper_of_bijective_appTop
end FermatProofs
end
