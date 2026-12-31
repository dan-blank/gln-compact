import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SmoothProperCurve
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.TwoChartMaps.FiniteFibresToAffineLine
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.TwoChartMaps.AffineFiniteLeftChart
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Opens_isAffineOpen_and_finite_aeval_of_twoChart_right

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Opens_isAffineOpen_and_finite_aeval_of_twoChart_right.AlgebraicGeometry Polynomial AlgebraicGeometry.Polynomial"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.resLE_comp_ι IsLocallyNoetherian IsOpenImmersion.lift Scheme.Opens.topIso_inv Scheme.Opens.toScheme_presheaf_map HasAffineProperty SmoothOfRelativeDimension IsProper LocallyOfFiniteType.isLocallyNoetherian Scheme.Opens.range_ι Scheme.Hom Scheme.Hom.resLE_appLE GeometricallyIntegral Scheme.Hom.germ_stalkMap_apply Scheme.stalkClosedPointTo_comp IsProper.eq_valuativeCriterion Scheme.SpecMap_stalkSpecializes_fromSpecStalk LocallyQuasiFinite IsFinite isAffine_of_isAffineHom IsSeparated.of_comp QuasiCompact Scheme.Pullback.range_fst IsAffine LocallyOfFiniteType Spec IsIntegral Spec.map Scheme.toSpecΓ_naturality Scheme.Hom.map_appLE_assoc Scheme.ΓSpecIso_inv_naturality Scheme Spec.map_surjective Scheme.Hom.appTop Scheme.toSpecΓ_appTop Scheme.stalkClosedPointTo IsOpenImmersion Scheme.Opens.topIso_hom Spec.map_base Scheme.Opens.ι_app_self germ_injective_of_isIntegral ValuativeCriterion.iff HasAffineProperty.iff_of_isAffine LocallyQuasiFinite.of_finite_preimage_singleton Spec.map_injective IsSeparated.valuativeCriterion locallyOfFiniteType_of_comp IsSeparated IsFinite.iff_isProper_and_isAffineHom Scheme.Spec_stalkClosedPointTo_fromSpecStalk toSpecΓ_SpecMap_ΓSpecIso_inv IsFinite.SpecMap_iff IsProper.of_valuativeCriterion IsAffineOpen IsNoetherian Scheme.Opens ValuativeCriterion.Existence Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE ValuativeCriterion Scheme.ΓSpecIso_naturality IsAffineHom Scheme.Opens.ι_appTop IsOpenImmersion.lift_fac IsFinite.of_isProper_of_locallyQuasiFinite Scheme.germ_stalkClosedPointTo toSpecΓ Scheme.Hom.appLE geometrically Scheme.ΓSpecIso Scheme.Hom.appLE_eq_app Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap Scheme.TwoAffineOpenCover.algebraOfHom SmoothProperCurve.isIntegral_pullback_Spec_field Scheme.Opens.finite_preimage_singleton_toSpecPolynomial"
p2m_open "AlgebraicGeometry"

variable {k : Type u} [CommRing k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))

namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Hom.resLE_comp_ι mem_basicOpen Opens.topIso_inv Opens.toScheme_presheaf_map germToFunctionField fromSpecStalk Opens.range_ι Hom Hom.resLE_appLE Γ Hom.germ_stalkMap_apply empty stalkClosedPointTo_comp topIso_hom SpecMap_stalkSpecializes_fromSpecStalk Pullback.range_fst topIso toSpecΓ_naturality Hom.map_appLE_assoc ΓSpecIso_inv_naturality Hom.appTop functionField toSpecΓ_appTop stalkClosedPointTo Opens.topIso_hom Opens.ι_app_self basicOpen Spec_stalkClosedPointTo_fromSpecStalk Opens Hom.appLE_map Hom.app_eq_appLE ΓSpecIso_naturality Opens.ι_appTop germ_stalkClosedPointTo Hom.appLE ΓSpecIso toSpecΓ Hom.appLE_eq_app TwoAffineOpenCover TwoAffineOpenCover.specMap TwoAffineOpenCover.algebraOfHom Opens.finite_preimage_singleton_toSpecPolynomial" namespace Opens p2m_export "AlgebraicGeometry.Scheme.Opens" "topIso_inv toScheme_presheaf_map toSpecΓ range_ι toSpecΓ_naturality toSpecΓ_appTop topIso_hom ι_app_self topIso ι ι_appTop ι_preimage_self finite_preimage_singleton_toSpecPolynomial" end Scheme.Opens
section general

open IsLocalRing

namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Hom.resLE_comp_ι mem_basicOpen Opens.topIso_inv Opens.toScheme_presheaf_map germToFunctionField fromSpecStalk Opens.range_ι Hom Hom.resLE_appLE Γ Hom.germ_stalkMap_apply empty stalkClosedPointTo_comp topIso_hom SpecMap_stalkSpecializes_fromSpecStalk Pullback.range_fst topIso toSpecΓ_naturality Hom.map_appLE_assoc ΓSpecIso_inv_naturality Hom.appTop functionField toSpecΓ_appTop stalkClosedPointTo Opens.topIso_hom Opens.ι_app_self basicOpen Spec_stalkClosedPointTo_fromSpecStalk Opens Hom.appLE_map Hom.app_eq_appLE ΓSpecIso_naturality Opens.ι_appTop germ_stalkClosedPointTo Hom.appLE ΓSpecIso toSpecΓ Hom.appLE_eq_app TwoAffineOpenCover TwoAffineOpenCover.specMap TwoAffineOpenCover.algebraOfHom Opens.finite_preimage_singleton_toSpecPolynomial" end Scheme
end general

end AlgebraicGeometry

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.resLE_comp_ι IsLocallyNoetherian IsOpenImmersion.lift Scheme.Opens.topIso_inv Scheme.Opens.toScheme_presheaf_map HasAffineProperty SmoothOfRelativeDimension IsProper LocallyOfFiniteType.isLocallyNoetherian Scheme.Opens.range_ι Scheme.Hom Scheme.Hom.resLE_appLE GeometricallyIntegral Scheme.Hom.germ_stalkMap_apply Scheme.stalkClosedPointTo_comp IsProper.eq_valuativeCriterion Scheme.SpecMap_stalkSpecializes_fromSpecStalk LocallyQuasiFinite IsFinite isAffine_of_isAffineHom IsSeparated.of_comp QuasiCompact Scheme.Pullback.range_fst IsAffine LocallyOfFiniteType Spec IsIntegral Spec.map Scheme.toSpecΓ_naturality Scheme.Hom.map_appLE_assoc Scheme.ΓSpecIso_inv_naturality Scheme Spec.map_surjective Scheme.Hom.appTop Scheme.toSpecΓ_appTop Scheme.stalkClosedPointTo IsOpenImmersion Scheme.Opens.topIso_hom Spec.map_base Scheme.Opens.ι_app_self germ_injective_of_isIntegral ValuativeCriterion.iff HasAffineProperty.iff_of_isAffine LocallyQuasiFinite.of_finite_preimage_singleton Spec.map_injective IsSeparated.valuativeCriterion locallyOfFiniteType_of_comp IsSeparated IsFinite.iff_isProper_and_isAffineHom Scheme.Spec_stalkClosedPointTo_fromSpecStalk toSpecΓ_SpecMap_ΓSpecIso_inv IsFinite.SpecMap_iff IsProper.of_valuativeCriterion IsAffineOpen IsNoetherian Scheme.Opens ValuativeCriterion.Existence Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE ValuativeCriterion Scheme.ΓSpecIso_naturality IsAffineHom Scheme.Opens.ι_appTop IsOpenImmersion.lift_fac IsFinite.of_isProper_of_locallyQuasiFinite Scheme.germ_stalkClosedPointTo toSpecΓ Scheme.Hom.appLE geometrically Scheme.ΓSpecIso Scheme.Hom.appLE_eq_app Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap Scheme.TwoAffineOpenCover.algebraOfHom SmoothProperCurve.isIntegral_pullback_Spec_field Scheme.Opens.finite_preimage_singleton_toSpecPolynomial"
p2m_open "AlgebraicGeometry"

variable {k : Type u} [CommRing k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))

end AlgebraicGeometry

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.resLE_comp_ι IsLocallyNoetherian IsOpenImmersion.lift Scheme.Opens.topIso_inv Scheme.Opens.toScheme_presheaf_map HasAffineProperty SmoothOfRelativeDimension IsProper LocallyOfFiniteType.isLocallyNoetherian Scheme.Opens.range_ι Scheme.Hom Scheme.Hom.resLE_appLE GeometricallyIntegral Scheme.Hom.germ_stalkMap_apply Scheme.stalkClosedPointTo_comp IsProper.eq_valuativeCriterion Scheme.SpecMap_stalkSpecializes_fromSpecStalk LocallyQuasiFinite IsFinite isAffine_of_isAffineHom IsSeparated.of_comp QuasiCompact Scheme.Pullback.range_fst IsAffine LocallyOfFiniteType Spec IsIntegral Spec.map Scheme.toSpecΓ_naturality Scheme.Hom.map_appLE_assoc Scheme.ΓSpecIso_inv_naturality Scheme Spec.map_surjective Scheme.Hom.appTop Scheme.toSpecΓ_appTop Scheme.stalkClosedPointTo IsOpenImmersion Scheme.Opens.topIso_hom Spec.map_base Scheme.Opens.ι_app_self germ_injective_of_isIntegral ValuativeCriterion.iff HasAffineProperty.iff_of_isAffine LocallyQuasiFinite.of_finite_preimage_singleton Spec.map_injective IsSeparated.valuativeCriterion locallyOfFiniteType_of_comp IsSeparated IsFinite.iff_isProper_and_isAffineHom Scheme.Spec_stalkClosedPointTo_fromSpecStalk toSpecΓ_SpecMap_ΓSpecIso_inv IsFinite.SpecMap_iff IsProper.of_valuativeCriterion IsAffineOpen IsNoetherian Scheme.Opens ValuativeCriterion.Existence Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE ValuativeCriterion Scheme.ΓSpecIso_naturality IsAffineHom Scheme.Opens.ι_appTop IsOpenImmersion.lift_fac IsFinite.of_isProper_of_locallyQuasiFinite Scheme.germ_stalkClosedPointTo toSpecΓ Scheme.Hom.appLE geometrically Scheme.ΓSpecIso Scheme.Hom.appLE_eq_app Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap Scheme.TwoAffineOpenCover.algebraOfHom SmoothProperCurve.isIntegral_pullback_Spec_field Scheme.Opens.finite_preimage_singleton_toSpecPolynomial"
p2m_open "AlgebraicGeometry"

variable {k : Type u} [CommRing k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))

end AlgebraicGeometry

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.resLE_comp_ι IsLocallyNoetherian IsOpenImmersion.lift Scheme.Opens.topIso_inv Scheme.Opens.toScheme_presheaf_map HasAffineProperty SmoothOfRelativeDimension IsProper LocallyOfFiniteType.isLocallyNoetherian Scheme.Opens.range_ι Scheme.Hom Scheme.Hom.resLE_appLE GeometricallyIntegral Scheme.Hom.germ_stalkMap_apply Scheme.stalkClosedPointTo_comp IsProper.eq_valuativeCriterion Scheme.SpecMap_stalkSpecializes_fromSpecStalk LocallyQuasiFinite IsFinite isAffine_of_isAffineHom IsSeparated.of_comp QuasiCompact Scheme.Pullback.range_fst IsAffine LocallyOfFiniteType Spec IsIntegral Spec.map Scheme.toSpecΓ_naturality Scheme.Hom.map_appLE_assoc Scheme.ΓSpecIso_inv_naturality Scheme Spec.map_surjective Scheme.Hom.appTop Scheme.toSpecΓ_appTop Scheme.stalkClosedPointTo IsOpenImmersion Scheme.Opens.topIso_hom Spec.map_base Scheme.Opens.ι_app_self germ_injective_of_isIntegral ValuativeCriterion.iff HasAffineProperty.iff_of_isAffine LocallyQuasiFinite.of_finite_preimage_singleton Spec.map_injective IsSeparated.valuativeCriterion locallyOfFiniteType_of_comp IsSeparated IsFinite.iff_isProper_and_isAffineHom Scheme.Spec_stalkClosedPointTo_fromSpecStalk toSpecΓ_SpecMap_ΓSpecIso_inv IsFinite.SpecMap_iff IsProper.of_valuativeCriterion IsAffineOpen IsNoetherian Scheme.Opens ValuativeCriterion.Existence Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE ValuativeCriterion Scheme.ΓSpecIso_naturality IsAffineHom Scheme.Opens.ι_appTop IsOpenImmersion.lift_fac IsFinite.of_isProper_of_locallyQuasiFinite Scheme.germ_stalkClosedPointTo toSpecΓ Scheme.Hom.appLE geometrically Scheme.ΓSpecIso Scheme.Hom.appLE_eq_app Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap Scheme.TwoAffineOpenCover.algebraOfHom SmoothProperCurve.isIntegral_pullback_Spec_field Scheme.Opens.finite_preimage_singleton_toSpecPolynomial"
p2m_open "AlgebraicGeometry"

open IsLocalRing

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))

open FermatProofs.S_AlgebraicGeometry_Scheme_Opens_isAffineOpen_and_finite_aeval_of_twoChart.AlgebraicGeometry (Scheme.Opens.isAffineOpen_and_finite_aeval_of_twoChart_of_le)
p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Opens" in

theorem Scheme.Opens.isAffineOpen_and_finite_aeval_of_twoChart_right_impl [IsNoetherianRing R]
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (U V : C.Opens) (f : Γ(C, U)) (g : Γ(C, V))
    (hcov : U ⊔ V = ⊤) (hVU : U ⊓ V = C.basicOpen f)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (hft : ∀ (K : Type u) [Field K] [Algebra R K],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
        ((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)) ⁻¹ᵁ V);
      Transcendental K (((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)).app V).hom g)) :
    IsAffineOpen V ∧
      (letI := Scheme.TwoAffineOpenCover.algebraOfHom c V
       (Polynomial.aeval g : R[X] →ₐ[R] Γ(C, V)).toRingHom.Finite) :=
  Scheme.Opens.isAffineOpen_and_finite_aeval_of_twoChart_of_le c V U (U ⊓ V) inf_le_right inf_le_left
    (fun _ hv hu => ⟨hu, hv⟩) g f (by rw [sup_comm]; exact hcov) hVU (by rw [mul_comm]; exact hfg) hft

end AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Opens_isAffineOpen_and_finite_aeval_of_twoChart_right.AlgebraicGeometry _root_.Polynomial _root_.AlgebraicGeometry.Polynomial in
theorem _root_.AlgebraicGeometry.Scheme.Opens.isAffineOpen_and_finite_aeval_of_twoChart_right
    {R : Type u} [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (U V : C.Opens) (f : Γ(C, U)) (g : Γ(C, V))
    (hcov : U ⊔ V = ⊤) (hVU : U ⊓ V = C.basicOpen f)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (hft : ∀ (K : Type u) [Field K] [Algebra R K],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
        ((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)) ⁻¹ᵁ V);
      Transcendental K (((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)).app V).hom g)) :
    IsAffineOpen V ∧
      (letI := Scheme.TwoAffineOpenCover.algebraOfHom c V
       (Polynomial.aeval g : R[X] →ₐ[R] Γ(C, V)).toRingHom.Finite) :=
  AlgebraicGeometry.Scheme.Opens.isAffineOpen_and_finite_aeval_of_twoChart_right_impl c U V f g hcov hVU hfg hft
end S_AlgebraicGeometry_Scheme_Opens_isAffineOpen_and_finite_aeval_of_twoChart_right
end FermatProofs
end
