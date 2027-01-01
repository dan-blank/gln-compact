import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorPower
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.TensorPowerSectionSmul
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.ZeroCocyclesGlobalSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.LocallyTrivial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.TensorPowerPolynomial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.SerreVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.IndependenceOfCover
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.EquivOfIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.EulerHilbertPolynomialMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.GeneratorPullback
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj


universe u

open CategoryTheory Opposite AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace S1Sketch

open AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}

theorem moduleRes_refl (M : X.Modules) {W : X.Opens} (h : W ≤ W) (x : Γ(M, W)) : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res M h x = x :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj_monoidalV2.S1Sketch.moduleRes_refl M h x

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isLocalization_basicOpen_of_finite_basicOpen_cover.AlgebraicGeometry.Scheme.Modules.LocGlue (rO)
theorem rM_smul (M : X.Modules) {W W' : X.Opens} (h : W ≤ W') (a : Γ(X, W')) (x : Γ(M, W')) :
    FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res M h (a • x) = rO h a • FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res M h x :=
  Scheme.Modules.map_smul M (homOfLE h) a x

theorem rM_add (M : X.Modules) {W W' : X.Opens} (h : W ≤ W') (x y : Γ(M, W')) :
    FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res M h (x + y) = FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res M h x + FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res M h y := map_add _ _ _

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj_monoidalV2.S1Sketch (coef)
end S1Sketch

namespace S1Sketch

open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of A)} {L : X.Modules}
  (𝔓 : L.ProjPresentation f N) (m : ℕ)

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj_monoidalV2.S1Sketch (Uc)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj_monoidalV2.S1Sketch (τ)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isLocalization_basicOpen_of_finite_basicOpen_cover.AlgebraicGeometry.Scheme.Modules.LocGlue (rO structureRes_pow)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj_monoidalV2.S1Sketch (coef isFrameOn_τ)
noncomputable def gcoef (U : X.Opens) (x : Γ(L.tensorPow m, U)) (i : Fin (N + 1)) : Γ(X, U ⊓ Uc 𝔓 i) :=
  coef (isFrameOn_τ 𝔓 m i) (le_top : U ⊓ Uc 𝔓 i ≤ ⊤) inf_le_right (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res (L.tensorPow m) inf_le_left x)

theorem structureRes_chartCoeff_eq (U : X.Opens) (x : Γ(L.tensorPow m, U)) (i j : Fin (N + 1)) {W : X.Opens}
    (hi : W ≤ U ⊓ Uc 𝔓 i) (hj : W ≤ U ⊓ Uc 𝔓 j) :
    rO hi (gcoef 𝔓 m U x i) = rO (hi.trans inf_le_right) (frameUnit 𝔓.toProj i j) ^ m * rO hj (gcoef 𝔓 m U x j) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj_monoidalV2.S1Sketch.structureRes_chartCoeff_eq 𝔓 m U x i j hi hj

theorem chartCoeff_twistCompatible (U : X.Opens) (x : Γ(L.tensorPow m, U)) : TwistCompatible 𝔓.toProj m U (gcoef 𝔓 m U x) :=
  fun i j => structureRes_chartCoeff_eq 𝔓 m U x i j _ _

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj_monoidalV2.S1Sketch (coef_add)
theorem gcoef_add (U : X.Opens) (x y : Γ(L.tensorPow m, U)) (i : Fin (N + 1)) :
    gcoef 𝔓 m U (x + y) i = gcoef 𝔓 m U x i + gcoef 𝔓 m U y i := by
  rw [gcoef, rM_add, coef_add]; rfl

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj_monoidalV2.S1Sketch (coef_mul_smul)
theorem gcoef_smul (U : X.Opens) (a : Γ(X, U)) (x : Γ(L.tensorPow m, U)) (i : Fin (N + 1)) :
    gcoef 𝔓 m U (a • x) i = rO inf_le_left a * gcoef 𝔓 m U x i := by
  rw [gcoef, rM_smul, coef_mul_smul]; rfl

noncomputable def eMap (U : X.Opens) : Γ(L.tensorPow m, U) →ₗ[Γ(X, U)] twistObj f 𝔓.toProj m U where
  toFun x := ⟨gcoef 𝔓 m U x, chartCoeff_twistCompatible 𝔓 m U x⟩
  map_add' x y := twistObj.ext (funext fun i => by
    show gcoef 𝔓 m U (x + y) i = gcoef 𝔓 m U x i + gcoef 𝔓 m U y i
    exact gcoef_add 𝔓 m U x y i)
  map_smul' a x := twistObj.ext (funext fun i => by
    show gcoef 𝔓 m U (a • x) i = restrictFun inf_le_left a * gcoef 𝔓 m U x i
    exact gcoef_smul 𝔓 m U a x i)

@[scoped simp] theorem eMap_val (U : X.Opens) (x : Γ(L.tensorPow m, U)) : (eMap 𝔓 m U x).val = gcoef 𝔓 m U x := rfl

end S1Sketch
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj.S1Sketch"

end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_linearMap_sections_tensorPow_twistObj
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_mul_pow_le_cechFinrank_zero_tensorPow


p2m_open "CategoryTheory CategoryTheory.MonoidalCategory Opposite TopologicalSpace AlgebraicGeometry Function Polynomial AlgebraicGeometry.Polynomial"

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

noncomputable section

namespace TensorPowH0LowerBound

section PartA

variable {k : Type*} [CommRing k]

p2m_export "TensorPowH0LowerBound" "step"

end PartA

end TensorPowH0LowerBound
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_mul_pow_le_cechFinrank_zero_tensorPow.TensorPowH0LowerBound"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_mul_pow_le_cechFinrank_zero_tensorPow.TensorPowH0LowerBound"

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_mul_pow_le_cechFinrank_zero_tensorPow_monoidalV2 (TensorPowH0LowerBound.main)
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_mul_pow_le_cechFinrank_zero_tensorPow
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_FiniteBySections_exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq


noncomputable section

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Filter"

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

theorem _root_.AlgebraicGeometry.Scheme.Modules.FiniteBySections.exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsIntegral X]
    (d : ℕ) (hd : topologicalKrullDim X = d)
    (𝓛 : X.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hfs : 𝓛.FiniteBySections f)
    (𝒦 : X.OrderedAffineCover) :
    ∃ q : Polynomial ℚ, 0 < q.coeff d ∧
      ∀ m : ℕ, ((OModulePresheaf.ofModules f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ) := by
  intros; apply _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_FiniteBySections_exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq_monoidalV2.solution <;> assumption
end
end S_AlgebraicGeometry_Scheme_Modules_FiniteBySections_exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq
end FermatProofs
