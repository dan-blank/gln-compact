import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.Proper
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Gluing.ZariskiRelativeGluingFinite
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.FormalGeometry.FormalFunctions.CoherentCoboundaries
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.BijectiveBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.ProperFlatNoetherianLocal
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_unit_of_isProper
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ
attribute [-instance] ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false
set_option linter.unusedSectionVars false

p2m_open "CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Polynomial AlgebraicGeometry.Polynomial"

universe u

noncomputable section

namespace ArtinReesH0Unit

section Setup

variable {A : Type u} [CommRing A] (I : Ideal A) {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A))

attribute [local instance] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.instCommRingRr

attribute [local instance] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.instAlgebraRr

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (Rr)
scoped instance [IsNoetherianRing A] : IsNoetherianRing (Rr I) :=
  inferInstanceAs (IsNoetherianRing ↥(reesAlgebra I))

abbrev Rr.val (r : Rr I) : A[X] := (show ↥(reesAlgebra I) from r).1

lemma Rr.coeff_mem (r : Rr I) (i : ℕ) : (Rr.val I r).coeff i ∈ I ^ i :=
  (mem_reesAlgebra_iff _ _).mp (show ↥(reesAlgebra I) from r).2 i

abbrev Rr.mk (p : A[X]) (hp : p ∈ reesAlgebra I) : Rr I := (show ↥(reesAlgebra I) from ⟨p, hp⟩)

abbrev Rr.incl : Rr I →+* A[X] := (reesAlgebra I).val.toRingHom

abbrev sX : Spec (CommRingCat.of A[X]) ⟶ Spec (CommRingCat.of (Rr I)) :=
  Spec.map (CommRingCat.ofHom (Rr.incl I))

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (π')
abbrev P₁ : Scheme.{u} := pullback (π' I q) (sX I)

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (P')
abbrev g : P₁ I q ⟶ P' I q := pullback.fst (π' I q) (sX I)

abbrev snd₁ : P₁ I q ⟶ Spec (CommRingCat.of A[X]) := pullback.snd (π' I q) (sX I)

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (fst')
abbrev p₁ : P₁ I q ⟶ P := g I q ≫ fst' I q

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (sA)
lemma reesSpecMaps_comp_eq_specMap_algebraMap : sX I ≫ sA I = Spec.map (CommRingCat.ofHom (algebraMap A A[X])) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (isPullback_P')
lemma isPullback_P₁ :
    IsPullback (p₁ I q) (snd₁ I q) q (Spec.map (CommRingCat.ofHom (algebraMap A A[X]))) := by
  rw [← reesSpecMaps_comp_eq_specMap_algebraMap]
  exact IsPullback.paste_horiz (IsPullback.of_hasPullback (π' I q) (sX I)) (isPullback_P' I q)

scoped instance : IsAffineHom (g I q) := MorphismProperty.pullback_fst _ _ inferInstance
attribute [local instance] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.instIsAffineHomFst'

def alg (U : P.Opens) : A →+* Γ(P, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ q.appLE ⊤ U le_top).hom

lemma alg_res {U V : P.Opens} (h : V ≤ U) (a : A) :
    P.presheaf.map (homOfLE h).op (alg q U a) = alg q V a := by
  simp only [alg, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

def T (W : (P₁ I q).Opens) : Γ(P₁ I q, W) :=
  ((snd₁ I q).appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom X)

def θ (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) : Γ(P, U)[X] →+* Γ(P₁ I q, W) :=
  eval₂RingHom ((p₁ I q).appLE U W e).hom (T I q W)

lemma θ_C (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) (c : Γ(P, U)) :
    θ I q U W e (C c) = ((p₁ I q).appLE U W e).hom c := by
  simp [θ]

lemma θ_X (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) :
    θ I q U W e X = T I q W := by
  simp [θ]

lemma θ_map (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) (r : A[X]) :
    θ I q U W e (Polynomial.map (alg q U) r) =
      ((snd₁ I q).appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom r) :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.θ_map I q U W e r

lemma θ_res {U U' : P.Opens} {W W' : (P₁ I q).Opens} (e : W ≤ p₁ I q ⁻¹ᵁ U)
    (e' : W' ≤ p₁ I q ⁻¹ᵁ U') (hU : U' ≤ U) (hW : W' ≤ W) (p : Γ(P, U)[X]) :
    (P₁ I q).presheaf.map (homOfLE hW).op (θ I q U W e p) =
      θ I q U' W' e' (Polynomial.map (P.presheaf.map (homOfLE hU).op).hom p) :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.θ_res I q e e' hU hW p

lemma θ_bijective {U : P.Opens} (hU : IsAffineOpen U) {W : (P₁ I q).Opens}
    (hW : W = p₁ I q ⁻¹ᵁ U ⊓ snd₁ I q ⁻¹ᵁ ⊤) :
    Function.Bijective (θ I q U W (hW.le.trans inf_le_left)) :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.θ_bijective I q hU hW

def algR₁ (W : (P₁ I q).Opens) : Rr I →+* Γ(P₁ I q, W) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (Rr I))).inv ≫ (g I q ≫ π' I q).appLE ⊤ W le_top).hom

lemma algR₁_eq_θ (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) (r : Rr I) :
    algR₁ I q W r = θ I q U W e (Polynomial.map (alg q U) (Rr.val I r)) :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.algR₁_eq_θ I q U W e r

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (algR)
lemma g_appLE_algR (W' : (P' I q).Opens) (r : Rr I) :
    ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom (algR I q W' r) = algR₁ I q (g I q ⁻¹ᵁ W') r := by
  simp only [algR, algR₁, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

lemma g_appLE_res {W W' : (P' I q).Opens} (h : W ≤ W') (x : Γ(P' I q, W')) :
    (P₁ I q).presheaf.map (homOfLE ((g I q).preimage_mono h)).op
        (((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x) =
      ((g I q).appLE W (g I q ⁻¹ᵁ W) le_rfl).hom ((P' I q).presheaf.map (homOfLE h).op x) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

def φg : OModulePresheaf.Hom (OModulePresheaf.unit (π' I q))
    (OModulePresheaf.pushforwardUnit (π' I q) (g I q)) where
  app W' :=
    { toFun := fun x => ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => by
        show ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom (algR I q W' r * (show Γ(P' I q, W') from x)) =
          algR₁ I q (g I q ⁻¹ᵁ W') r * ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x
        rw [map_mul, g_appLE_algR] }
  app_smul W' a x := by
    show ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom (a * (show Γ(P' I q, W') from x)) =
      ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom a * ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x
    exact map_mul _ a x
  naturality {W W'} h := by
    refine LinearMap.ext fun x => ?_
    exact (g_appLE_res I q h x).symm

lemma φg_app (W' : (P' I q).Opens) (x : Γ(P' I q, W')) :
    (φg I q).app W' x = ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x := rfl

abbrev F' : OModulePresheaf (π' I q) := OModulePresheaf.im (φg I q)

abbrev F'val {W' : (P' I q).Opens} (y : (F' I q).obj W') : Γ(P₁ I q, g I q ⁻¹ᵁ W') := y.1

lemma F'_exists {W' : (P' I q).Opens} (y : (F' I q).obj W') :
    ∃ x, ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x = F'val I q y :=
  LinearMap.mem_range.mp y.2

lemma mem_F'_iff (W' : (P' I q).Opens)
    (y : (OModulePresheaf.pushforwardUnit (π' I q) (g I q)).obj W') :
    y ∈ LinearMap.range ((φg I q).app W') ↔
      ∃ x, ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x = (show Γ(P₁ I q, g I q ⁻¹ᵁ W') from y) :=
  LinearMap.mem_range

lemma F'_res_val {W W' : (P' I q).Opens} (h : W ≤ W') (y : (F' I q).obj W') :
    F'val I q ((F' I q).res h y) =
      (P₁ I q).presheaf.map (homOfLE ((g I q).preimage_mono h)).op (F'val I q y) := rfl

lemma F'_smul_val (W' : (P' I q).Opens) (a : Γ(P' I q, W')) (y : (F' I q).obj W') :
    F'val I q (a • y) = ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom a * F'val I q y := rfl

lemma F'_rsmul_val (W' : (P' I q).Opens) (r : Rr I) (y : (F' I q).obj W') :
    F'val I q (r • y) = algR₁ I q (g I q ⁻¹ᵁ W') r * F'val I q y := rfl

lemma F'_add_val (W' : (P' I q).Opens) (y y' : (F' I q).obj W') :
    F'val I q (y + y') = F'val I q y + F'val I q y' := rfl

lemma F'_zero_val (W' : (P' I q).Opens) : F'val I q (0 : (F' I q).obj W') = 0 := rfl

lemma F'_ext {W' : (P' I q).Opens} {y y' : (F' I q).obj W'} (h : F'val I q y = F'val I q y') :
    y = y' := Subtype.ext h

lemma isCoherent_F' : (F' I q).IsCoherent :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.isCoherent_F' I q

lemma isQuasicoherent_F' : (F' I q).IsQuasicoherent :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.isQuasicoherent_F' I q

variable (K : P.OrderedAffineCover)

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (K' K'_inter)
lemma hW {i : ℕ} (s : K.Idx i) :
    g I q ⁻¹ᵁ (K' I q K).inter s = p₁ I q ⁻¹ᵁ K.inter s ⊓ snd₁ I q ⁻¹ᵁ ⊤ := by
  rw [K'_inter, Scheme.Hom.preimage_top, inf_top_eq, Scheme.Hom.comp_preimage]

lemma e_s {i : ℕ} (s : K.Idx i) : g I q ⁻¹ᵁ (K' I q K).inter s ≤ p₁ I q ⁻¹ᵁ K.inter s :=
  (hW I q K s).le.trans inf_le_left

end Setup

section Cochains

variable {A : Type u} [CommRing A] (I : Ideal A) {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A))
  [IsSeparated q] (K : P.OrderedAffineCover)

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (K' isAffineOpen_coverInter)
def ΦC {i : ℕ} (s : K.Idx i) : Γ(P₁ I q, g I q ⁻¹ᵁ (K' I q K).inter s) ≃+* Γ(P, K.inter s)[X] :=
  (RingEquiv.ofBijective (θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s))
    (θ_bijective I q (isAffineOpen_coverInter q K s) (hW I q K s))).symm

lemma ΦC_θ {i : ℕ} (s : K.Idx i) (p : Γ(P, K.inter s)[X]) :
    ΦC I q K s (θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s) p) = p :=
  (RingEquiv.ofBijective _ (θ_bijective I q (isAffineOpen_coverInter q K s) (hW I q K s))).symm_apply_apply p

attribute [local instance] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.instCommRingRr
open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (Rr)
lemma ΦC_algR₁ {i : ℕ} (s : K.Idx i) (r : Rr I) :
    ΦC I q K s (algR₁ I q _ r) = Polynomial.map (alg q (K.inter s)) (Rr.val I r) := by
  rw [algR₁_eq_θ I q (K.inter s) _ (e_s I q K s), ΦC_θ]

def coeffC (i j : ℕ) (z : (F' I q).cochain (K' I q K) i) : (OModulePresheaf.unit q).cochain K i :=
  fun s => (ΦC I q K s (F'val I q (z s))).coeff j

lemma coeffC_apply (i j : ℕ) (z : (F' I q).cochain (K' I q K) i) (s : K.Idx i) :
    coeffC I q K i j z s = (ΦC I q K s (F'val I q (z s))).coeff j := rfl

lemma coeffC_add (i j : ℕ) (z z' : (F' I q).cochain (K' I q K) i) :
    coeffC I q K i j (z + z') = coeffC I q K i j z + coeffC I q K i j z' :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.coeffC_add I q K i j z z'

lemma coeffC_zero (i j : ℕ) : coeffC I q K i j 0 = 0 :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.coeffC_zero I q K i j

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (P')
def F'valHom (W' : (P' I q).Opens) : (F' I q).obj W' →+ Γ(P₁ I q, g I q ⁻¹ᵁ W') :=
  { toFun := F'val I q, map_zero' := rfl, map_add' := fun _ _ => rfl }

lemma F'valHom_apply (W' : (P' I q).Opens) (y : (F' I q).obj W') : F'valHom I q W' y = F'val I q y := rfl

lemma coeffC_smul (i j : ℕ) (r : Rr I) (z : (F' I q).cochain (K' I q K) i) :
    coeffC I q K i j (r • z) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, ((Rr.val I r).coeff x.1) • coeffC I q K i x.2 z :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.coeffC_smul I q K i j r z

def Sθ {i : ℕ} (s : K.Idx i) : Subring Γ(P, K.inter s)[X] :=
  (((g I q).appLE ((K' I q K).inter s) _ le_rfl).hom.range).comap
    (θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s))

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (π')
lemma mem_range_of_mem_Sθ {i : ℕ} (s : K.Idx i) {p : Γ(P, K.inter s)[X]} (hp : p ∈ Sθ I q K s) :
    (show (OModulePresheaf.pushforwardUnit (π' I q) (g I q)).obj ((K' I q K).inter s) from
      θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s) p) ∈
      LinearMap.range ((φg I q).app ((K' I q K).inter s)) :=
  (mem_F'_iff I q _ _).mpr (RingHom.mem_range.mp (Subring.mem_comap.mp hp))

lemma C_mem_Sθ {i : ℕ} (s : K.Idx i) (c : Γ(P, K.inter s)) : C c ∈ Sθ I q K s :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.C_mem_Sθ I q K s c

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (algR)
lemma map_mem_Sθ {i : ℕ} (s : K.Idx i) (r : Rr I) :
    Polynomial.map (alg q (K.inter s)) (Rr.val I r) ∈ Sθ I q K s := by
  refine Subring.mem_comap.mpr (RingHom.mem_range.mpr ⟨algR I q _ r, ?_⟩)
  rw [g_appLE_algR, algR₁_eq_θ I q (K.inter s) _ (e_s I q K s)]

lemma monomial_mem_Sθ {i : ℕ} (s : K.Idx i) {k : ℕ} {x : Γ(P, K.inter s)}
    (hx : x ∈ Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) le_top).hom (I ^ k)) :
    monomial k x ∈ Sθ I q K s :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.monomial_mem_Sθ I q K s hx

def zC (i k : ℕ) (b : (OModulePresheaf.unit q).cochain K i)
    (hb : ∀ s : K.Idx i, b s ∈ Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) le_top).hom (I ^ k)) :
    (F' I q).cochain (K' I q K) i :=
  fun s => ⟨_, mem_range_of_mem_Sθ I q K s (monomial_mem_Sθ I q K s (hb s))⟩

lemma value_monomialCochain (i k : ℕ) (b : (OModulePresheaf.unit q).cochain K i) (hb) (s : K.Idx i) :
    F'val I q (zC I q K i k b hb s) =
      θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s) (monomial k (b s)) := rfl

lemma coeff_monomialCochain (i k j : ℕ) (b : (OModulePresheaf.unit q).cochain K i) (hb) :
    coeffC I q K i j (zC I q K i k b hb) = if j = k then b else 0 := by
  apply _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.coeff_monomialCochain <;> assumption

lemma value_differential_monomialCochain (i k : ℕ) (b : (OModulePresheaf.unit q).cochain K i) (hb) (s : K.Idx (i + 1)) :
    F'val I q ((F' I q).d (K' I q K) i (zC I q K i k b hb) s) =
      θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter s) (e_s I q K s)
        (monomial k ((OModulePresheaf.unit q).d K i b s)) := by
  apply _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.value_differential_monomialCochain <;> assumption

lemma differential_monomialCochain_eq_zero (i k : ℕ) (b : (OModulePresheaf.unit q).cochain K i) (hb)
    (hdb : (OModulePresheaf.unit q).d K i b = 0) :
    (F' I q).d (K' I q K) i (zC I q K i k b hb) = 0 := by
  apply _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.differential_monomialCochain_eq_zero <;> assumption

end Cochains

section Main

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {P : Scheme.{u}}
  (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q] (K : P.OrderedAffineCover)

lemma mem_map_of_mem_smul_top (I' : Ideal A) {z : (OModulePresheaf.unit q).cochain K 0}
    (hz : z ∈ I' • (⊤ : Submodule A ((OModulePresheaf.unit q).cochain K 0))) (s : K.Idx 0) :
    (show Γ(P, K.inter s) from z s) ∈
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ q.appLE ⊤ (K.inter s) le_top).hom I' := by
  refine Submodule.smul_induction_on hz (fun a ha x _ => ?_) (fun x y hx hy => Ideal.add_mem _ hx hy)
  show alg q (K.inter s) a * (show Γ(P, K.inter s) from x s) ∈ Ideal.map (alg q (K.inter s)) I'
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)

attribute [local instance] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries.instCommRingRr
open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_of_isProper.ArtinReesCoboundaries (K' Rr)
def Z0 : Submodule (Rr I) ((F' I q).cochain (K' I q K) 0) :=
  LinearMap.ker ((F' I q).d (K' I q K) 0)

lemma mem_Z0 (z : (F' I q).cochain (K' I q K) 0) :
    z ∈ Z0 I q K ↔ (F' I q).d (K' I q K) 0 z = 0 := LinearMap.mem_ker

scoped instance : Module.Finite (Rr I) (Z0 I q K) :=
  (AlgebraicGeometry.OModulePresheaf.cechFinite_of_isProper (F' I q) (isCoherent_F' I q)
    (isQuasicoherent_F' I q) (K' I q K)).1

scoped instance : _root_.IsNoetherian (Rr I) (Z0 I q K) := isNoetherian_of_isNoetherianRing_of_finite _ _

def zZ (k : ℕ) (z : (OModulePresheaf.unit q).cochain K 0)
    (hz₁ : (OModulePresheaf.unit q).d K 0 z = 0)
    (hz₂ : ∀ s : K.Idx 0, z s ∈ Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) le_top).hom (I ^ k)) : Z0 I q K :=
  ⟨zC I q K 0 k z hz₂, (mem_Z0 I q K _).mpr (differential_monomialCochain_eq_zero I q K 0 k z hz₂ hz₁)⟩

def gens (m : ℕ) : Set (Z0 I q K) :=
  {x | ∃ k, k ≤ m ∧ ∃ z hz₁ hz₂, x = zZ I q K k z hz₁ hz₂}

def N (m : ℕ) : Submodule (Rr I) (Z0 I q K) := Submodule.span (Rr I) (gens I q K m)

lemma N_mono : Monotone (N I q K) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨k, hk, z, hz₁, hz₂, hx⟩ => ⟨k, hk.trans h, z, hz₁, hz₂, hx⟩

def Good (c₀ : ℕ) (x : Z0 I q K) : Prop :=
  ∀ j, coeffC I q K 0 j x.1 ∈ I ^ (j - c₀) • (OModulePresheaf.unit q).H0 K

lemma good_of_mem (c₀ : ℕ) {x : Z0 I q K} (hx : x ∈ N I q K c₀) : Good I q K c₀ x := by
  unfold N at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨k, hk, z, hz₁, hz₂, rfl⟩ := h
    intro j
    show coeffC I q K 0 j (zC I q K 0 k z hz₂) ∈ _
    rw [coeff_monomialCochain]
    split_ifs with hj
    · subst hj
      rw [Nat.sub_eq_zero_of_le hk, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact LinearMap.mem_ker.mpr hz₁
    · exact Submodule.zero_mem _
  | zero =>
    intro j
    rw [Submodule.coe_zero, coeffC_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro j
    rw [Submodule.coe_add, coeffC_add]
    exact Submodule.add_mem _ (hx j) (hy j)
  | smul r x _ hx =>
    intro j
    rw [Submodule.coe_smul, coeffC_smul]
    refine Submodule.sum_mem _ fun y hy => ?_
    have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
    have h1 : (Rr.val I r).coeff y.1 • coeffC I q K 0 y.2 x.1 ∈
        (I ^ y.1 * I ^ (y.2 - c₀)) • (OModulePresheaf.unit q).H0 K := by
      rw [Submodule.mul_smul]
      exact Submodule.smul_mem_smul (Rr.coeff_mem I r y.1) (hx y.2)
    refine Submodule.smul_mono_left ?_ h1
    rw [← pow_add]
    exact Ideal.pow_le_pow_right (by omega)

theorem _root_.AlgebraicGeometry.OModulePresheaf.exists_H0_inf_pow_smul_le_pow_smul_H0_unit_of_isProper (n : ℕ) :
    ∃ c : ℕ, (OModulePresheaf.unit q).H0 K ⊓
        I ^ (n + c) • (⊤ : Submodule A ((OModulePresheaf.unit q).cochain K 0)) ≤
      I ^ n • (OModulePresheaf.unit q).H0 K := by
  obtain ⟨c₀, hc₀⟩ := (monotone_stabilizes_iff_noetherian (R := Rr I) (M := Z0 I q K)).mpr
    inferInstance ⟨N I q K, N_mono I q K⟩
  refine ⟨c₀, fun z hz => ?_⟩
  have hz₁ : (OModulePresheaf.unit q).d K 0 z = 0 := LinearMap.mem_ker.mp hz.1
  have hz₂ : ∀ s : K.Idx 0, z s ∈ Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) le_top).hom (I ^ (n + c₀)) :=
    mem_map_of_mem_smul_top q K (I ^ (n + c₀)) hz.2
  have hmem : zZ I q K (n + c₀) z hz₁ hz₂ ∈ N I q K (n + c₀) :=
    Submodule.subset_span ⟨n + c₀, le_rfl, z, hz₁, hz₂, rfl⟩
  have hstab : N I q K c₀ = N I q K (n + c₀) := hc₀ (n + c₀) (Nat.le_add_left c₀ n)
  rw [← hstab] at hmem

  have key := good_of_mem I q K c₀ hmem (n + c₀)
  change coeffC I q K 0 (n + c₀) (zC I q K 0 (n + c₀) z hz₂) ∈ _ at key
  rwa [coeff_monomialCochain, ite_eq_left rfl, Nat.add_sub_cancel] at key

end Main

end ArtinReesH0Unit
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_unit_of_isProper.ArtinReesH0Unit"

end
end S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_unit_of_isProper
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero
attribute [-instance] ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry"

noncomputable section

namespace ArtinReesH0SquareZero

p2m_open "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.AffineZariskiSite TrivSqZeroExt"

variable {A : Type u} [CommRing A] {P : Scheme.{u}} {q : P ⟶ Spec (.of A)} (F : OModulePresheaf q)

attribute [local instance] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero.instModuleMop

attribute [local instance] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero.instIsCentralScalar

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero (T)
example (U : P.Opens) : CommRing (T F U) := inferInstance

attribute [local simp] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero.fst_ρ

attribute [local simp] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero.snd_ρ

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero (ρ ρ_comp)
lemma ρ_ρ {U V W : P.Opens} (h : W ≤ V) (h' : V ≤ U) (x : T F U) : ρ F h (ρ F h' x) = ρ F (h.trans h') x :=
  RingHom.congr_fun (ρ_comp F h h') x

attribute [local simp] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero.Tfun_obj

attribute [local simp] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero.Tfun_map

attribute [local simp] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero.α_app

variable {F}

section Scheme

variable (hq : F.IsQuasicoherent)

attribute [local instance] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero.instIsLocallyDirectedI₀SchemeDirectedCoverCompFunctorDForget

attribute [local instance] FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero.ιU_isOpenImmersion

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero (D ιU)
@[reassoc]
lemma SpecMap_ι {U V : P.AffineZariskiSite} (i : U ⟶ V) :
    Spec.map (CommRingCat.ofHom (ρ F (toOpens_mono i.le))) ≫ ιU hq V = ιU hq U :=
  colimit.w (D hq).functor i

end Scheme

section Transport

variable [IsSeparated q] (hq : F.IsQuasicoherent) (K : P.OrderedAffineCover)

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero (algebraMap_smul_eq σT σT_apply)
lemma σT_mul_inr (U : P.Opens) (a : A) (m : F.obj U) : σT F U a * inr m = inr (a • m) := by
  rw [σT_apply, inl_mul_inr, algebraMap_smul_eq]

lemma snd_σT_mul (U : P.Opens) (a : A) (t : T F U) : (σT F U a * t).snd = a • t.snd := by
  rw [σT_apply, inl_mul_eq_smul, snd_smul, algebraMap_smul_eq]

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero (KY Y p σY)
lemma unitY_smul {i : ℕ} (s : K.Idx i) (a : A) (y : Γ(Y hq, (KY hq K).inter s)) :
    (a • (show (OModulePresheaf.unit (p hq ≫ q)).obj ((KY hq K).inter s) from y)) =
      (show (OModulePresheaf.unit (p hq ≫ q)).obj ((KY hq K).inter s) from σY hq K s a * y) := rfl

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero (eY sectionsEquivInter_structureMap)
lemma eY_smul_eq_mul {i : ℕ} (s : K.Idx i) (a : A) (y : Γ(Y hq, (KY hq K).inter s)) :
    eY hq K s (show Γ(Y hq, (KY hq K).inter s) from
        a • (show (OModulePresheaf.unit (p hq ≫ q)).obj ((KY hq K).inter s) from y)) =
      σT F (K.inter s) a * eY hq K s y := by
  rw [unitY_smul, map_mul, sectionsEquivInter_structureMap]

lemma eY_symm_mul_eq_smul {i : ℕ} (s : K.Idx i) (a : A) (t : T F (K.inter s)) :
    (eY hq K s).symm (σT F (K.inter s) a * t) = (show Γ(Y hq, (KY hq K).inter s) from
      a • (show (OModulePresheaf.unit (p hq ≫ q)).obj ((KY hq K).inter s) from (eY hq K s).symm t)) := by
  apply (eY hq K s).injective
  rw [eY_smul_eq_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero (Ψ)
def L : F.cochain K 0 →ₗ[A] (OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) 0 where
  toFun z := Ψ hq K 0 fun s => inr (z s)
  map_add' z z' := by
    funext s
    change (eY hq K s).symm (inr (z s + z' s)) = (eY hq K s).symm (inr (z s)) + (eY hq K s).symm (inr (z' s))
    rw [inr_add, map_add]
  map_smul' a z := by
    funext s
    change (eY hq K s).symm (inr (a • z s)) = (show Γ(Y hq, (KY hq K).inter s) from
      a • (show (OModulePresheaf.unit (p hq ≫ q)).obj ((KY hq K).inter s) from (eY hq K s).symm (inr (z s))))
    rw [← σT_mul_inr, eY_symm_mul_eq_smul]

lemma L_apply (z : F.cochain K 0) : L hq K z = Ψ hq K 0 fun s => inr (z s) := rfl

def Q : (OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) 0 →ₗ[A] F.cochain K 0 where
  toFun v s := (eY hq K s (v s)).snd
  map_add' v v' := by
    funext s
    exact (congrArg TrivSqZeroExt.snd (map_add (eY hq K s) (v s) (v' s))).trans (snd_add _ _)
  map_smul' a v := by
    funext s
    change (eY hq K s (show Γ(Y hq, (KY hq K).inter s) from
      a • (show (OModulePresheaf.unit (p hq ≫ q)).obj ((KY hq K).inter s) from v s))).snd =
      a • (eY hq K s (v s)).snd
    rw [eY_smul_eq_mul, snd_σT_mul]

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero (Φ)
lemma Q_apply (v : (OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) 0) (s : K.Idx 0) :
    Q hq K v s = (Φ hq K 0 v s).snd := rfl

lemma Q_L (z : F.cochain K 0) : Q hq K (L hq K z) = z := by
  funext s
  change (eY hq K s ((eY hq K s).symm (inr (z s)))).snd = z s
  rw [RingEquiv.apply_symm_apply, snd_inr]

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero (trivSqZeroDifferential_inr Φ_d Φ_Ψ)
lemma L_mem_H0 {z : F.cochain K 0} (hz : F.d K 0 z = 0) :
    L hq K z ∈ (OModulePresheaf.unit (p hq ≫ q)).H0 (KY hq K) := by
  rw [LinearMap.mem_ker]
  have h1 : Φ hq K 1 ((OModulePresheaf.unit (p hq ≫ q)).d (KY hq K) 0 (L hq K z)) = 0 := by
    rw [Φ_d, L_apply, Φ_Ψ]
    funext s
    rw [trivSqZeroDifferential_inr, hz, Pi.zero_apply, inr_zero, Pi.zero_apply]
  funext s
  have := congr_fun h1 s
  exact (eY hq K s).map_eq_zero_iff.mp this

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero (snd_trivSqZeroDifferential)
lemma Q_mem_H0 {v : (OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) 0}
    (hv : (OModulePresheaf.unit (p hq ≫ q)).d (KY hq K) 0 v = 0) : Q hq K v ∈ F.H0 K := by
  rw [LinearMap.mem_ker]
  funext s
  change F.d K 0 (fun t => (Φ hq K 0 v t).snd) s = 0
  rw [← snd_trivSqZeroDifferential, ← Φ_d, hv]
  change (eY hq K s 0).snd = 0
  rw [map_zero, snd_zero]

end Transport

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper.FormalGAGASquareZero (KY isFinite_p p)
theorem main [IsNoetherianRing A] (I : Ideal A) [IsProper q] (hc : F.IsCoherent) (hq : F.IsQuasicoherent)
    (K : P.OrderedAffineCover) (n : ℕ) :
    ∃ c : ℕ, F.H0 K ⊓ I ^ (n + c) • (⊤ : Submodule A (F.cochain K 0)) ≤ I ^ n • F.H0 K := by
  have : IsFinite (p hq) := isFinite_p hq hc
  obtain ⟨c, hc'⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_H0_inf_pow_smul_le_pow_smul_H0_unit_of_isProper I (p hq ≫ q)
      (KY hq K) n
  refine ⟨c, fun z hz => ?_⟩

  have h1 : L hq K z ∈ (OModulePresheaf.unit (p hq ≫ q)).H0 (KY hq K) ⊓
      I ^ (n + c) • (⊤ : Submodule A ((OModulePresheaf.unit (p hq ≫ q)).cochain (KY hq K) 0)) := by
    refine ⟨L_mem_H0 hq K (LinearMap.mem_ker.mp hz.1), ?_⟩
    have h := Submodule.mem_map_of_mem (f := L hq K) hz.2
    rw [Submodule.map_smul''] at h
    exact Submodule.smul_mono le_rfl le_top h

  have h2 := Submodule.mem_map_of_mem (f := Q hq K) (hc' h1)
  rw [Submodule.map_smul'', Q_L] at h2
  refine Submodule.smul_mono le_rfl ?_ h2
  rintro _ ⟨v, hv, rfl⟩
  exact Q_mem_H0 hq K (LinearMap.mem_ker.mp hv)

end ArtinReesH0SquareZero
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper.ArtinReesH0SquareZero"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper.ArtinReesH0SquareZero"

theorem _root_.AlgebraicGeometry.OModulePresheaf.exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    (F : OModulePresheaf q) (hc : F.IsCoherent) (hqc : F.IsQuasicoherent)
    (K : P.OrderedAffineCover) (n : ℕ) :
    ∃ c : ℕ, F.H0 K ⊓ I ^ (n + c) • (⊤ : Submodule A (F.cochain K 0)) ≤ I ^ n • F.H0 K :=
  ArtinReesH0SquareZero.main I hc hqc K n
end S_AlgebraicGeometry_OModulePresheaf_exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper
end FermatProofs
end
