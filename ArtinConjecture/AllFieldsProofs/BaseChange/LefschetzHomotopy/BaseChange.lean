import Mathlib
import ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
open CategoryTheory Limits Opposite IsLocalRing TensorProduct

section General
variable {W : Type} [CommRing W] (A : Type) [CommRing A] [Algebra W A] (M : Type) [AddCommGroup M] [Module W M]

private def bcT : Module.Dual W M ⊗[W] M →+ Module.Dual A (A ⊗[W] M) ⊗[A] (A ⊗[W] M) :=
  TensorProduct.liftAddHom
    { toFun := fun φ =>
        { toFun := fun m => Module.Dual.baseChange A φ ⊗ₜ[A] ((1 : A) ⊗ₜ[W] m)
          map_zero' := by simp
          map_add' := by intros; simp [TensorProduct.tmul_add] }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [TensorProduct.add_tmul] }
    (by
      intro c φ m
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_smul]
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
      exact (TensorProduct.tmul_smul _ _ _).symm)

@[simp] private lemma baseChange_dual_tensor_tmul (φ : Module.Dual W M) (m : M) :
    bcT A M (φ ⊗ₜ m) = Module.Dual.baseChange A φ ⊗ₜ[A] ((1 : A) ⊗ₜ[W] m) := rfl

end General

variable {W : Type} [CommRing W] (I : Ideal W)

end ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
