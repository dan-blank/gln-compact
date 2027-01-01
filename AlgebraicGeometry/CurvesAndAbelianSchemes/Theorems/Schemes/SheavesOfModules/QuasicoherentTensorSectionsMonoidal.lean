import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.QuasicoherentTensorSections
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_lift_tensorSectionsBilin_of_isQuasicoherent_monoidalV2


universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TensorProduct Opposite"

noncomputable section

namespace QuasicoherentTensorSections

variable {X : Scheme.{u}}

section BasicOpen

variable (N : X.Modules) (U : X.Opens) (f : Γ(X, U))

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_lift_tensorSectionsBilin_of_isQuasicoherent.QuasicoherentTensorSections (moduleOnBasicOpen)
attribute [local instance] moduleOnBasicOpen

scoped instance isScalarTower_moduleOnBasicOpen : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) Γ(N, X.basicOpen f) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

end BasicOpen

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_lift_tensorSectionsBilin_of_isQuasicoherent.QuasicoherentTensorSections (moduleOnBasicOpen)
attribute [local instance] moduleOnBasicOpen

section Theta

variable (L M : X.Modules)

variable (U : X.Opens) (f : Γ(X, U))

def tensorBasicOpenEquiv (hU : IsAffineOpen U) :
    Γ(L, X.basicOpen f) ⊗[Γ(X, X.basicOpen f)] Γ(M, X.basicOpen f) ≃ₗ[Γ(X, U)]
      Γ(L, X.basicOpen f) ⊗[Γ(X, U)] Γ(M, X.basicOpen f) :=
  haveI : IsLocalization.Away f Γ(X, X.basicOpen f) := hU.isLocalization_basicOpen f
  (IsLocalization.moduleTensorEquiv (Submonoid.powers f) Γ(X, X.basicOpen f)
    Γ(L, X.basicOpen f) Γ(M, X.basicOpen f)).restrictScalars Γ(X, U)

theorem tensorBasicOpenEquiv_tmul (hU : IsAffineOpen U) (x : Γ(L, X.basicOpen f)) (y : Γ(M, X.basicOpen f)) :
    tensorBasicOpenEquiv L M U f hU (x ⊗ₜ[Γ(X, X.basicOpen f)] y) = x ⊗ₜ[Γ(X, U)] y := rfl

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_lift_tensorSectionsBilin_of_isQuasicoherent.QuasicoherentTensorSections (tensorBasicOpenMap tensorBasicOpenMap_tmul theta theta_tmul)
theorem tensorBasicOpenMap_tensorBasicOpenEquiv (hU : IsAffineOpen U)
    (w : Γ(L, X.basicOpen f) ⊗[Γ(X, X.basicOpen f)] Γ(M, X.basicOpen f)) :
    tensorBasicOpenMap L M U f (tensorBasicOpenEquiv L M U f hU w) = theta L M (X.basicOpen f) w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul x y => rw [tensorBasicOpenEquiv_tmul, tensorBasicOpenMap_tmul, theta_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

end Theta

section Injective

variable (L M : X.Modules)

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_lift_tensorSectionsBilin_of_isQuasicoherent.QuasicoherentTensorSections (resT resT_tmul restrictToBasicOpen)
theorem tensorBasicOpenEquiv_resT (U : X.Opens) (hU : IsAffineOpen U) (g : Γ(X, U)) (z : Γ(L, U) ⊗[Γ(X, U)] Γ(M, U)) :
    tensorBasicOpenEquiv L M U g hU (resT L M U (homOfLE (X.basicOpen_le g)) z) =
      TensorProduct.map (restrictToBasicOpen L U g) (restrictToBasicOpen M U g) z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul s t => rw [resT_tmul, tensorBasicOpenEquiv_tmul, TensorProduct.map_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

end Injective

end QuasicoherentTensorSections
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_lift_tensorSectionsBilin_of_isQuasicoherent_monoidalV2.QuasicoherentTensorSections"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_lift_tensorSectionsBilin_of_isQuasicoherent_monoidalV2.QuasicoherentTensorSections"

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_lift_tensorSectionsBilin_of_isQuasicoherent (QuasicoherentTensorSections.theta_bijective)
open QuasicoherentTensorSections in
theorem _root_.AlgebraicGeometry.Scheme.Modules.bijective_lift_tensorSectionsBilin_of_isQuasicoherent_monoidalV2
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) {L M : X.Modules}
    (hL : (OModulePresheaf.ofModules π L).IsQuasicoherent) (hM : (OModulePresheaf.ofModules π M).IsQuasicoherent)
    (U : X.affineOpens) :
    Function.Bijective (TensorProduct.lift (Scheme.Modules.tensorSectionsBilin L M U) :
      Γ(L, U) ⊗[Γ(X, U)] Γ(M, U) →ₗ[Γ(X, U)] Γ(L ⊗ M, U)) := by
  intros; solve_by_elim (maxDepth := 8) [_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_bijective_lift_tensorSectionsBilin_of_isQuasicoherent.solution]
end S_AlgebraicGeometry_Scheme_Modules_bijective_lift_tensorSectionsBilin_of_isQuasicoherent_monoidalV2
end FermatProofs
