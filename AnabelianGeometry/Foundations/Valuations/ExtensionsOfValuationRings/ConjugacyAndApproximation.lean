import Mathlib
import AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.Centre

noncomputable section
namespace PadicSections
namespace G
namespace PlaceCenterApproximation

open IntegralClosureFractions IntegralClosureCenter
open scoped Pointwise

variable {F F' : Type} [Field F] [Field F'] [Algebra F F'] (V : ValuationSubring F)

theorem int_map (σ : F' ≃ₐ[F] F') {b : F'} (hb : IsIntegral V b) : IsIntegral V (σ b) :=
  hb.map ((σ : F' →ₐ[F] F').restrictScalars V)

instance act : MulSemiringAction (F' ≃ₐ[F] F') (integralClosure V F') where
  smul σ b := ⟨σ b, (mem_integralClosure_iff _ _).2 (int_map V σ (isInt V b))⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_add σ _ _ := Subtype.ext (map_add σ _ _)
  smul_one σ := Subtype.ext (map_one σ)
  smul_mul σ _ _ := Subtype.ext (map_mul σ _ _)

instance comm : SMulCommClass (F' ≃ₐ[F] F') V (integralClosure V F') where
  smul_comm σ a b := by
    apply Subtype.ext
    change σ (a • (b : F')) = a • σ b
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply V F F',
      AlgEquiv.commutes]

instance inv [FiniteDimensional F F'] [IsGalois F F'] :
    Algebra.IsInvariant V (integralClosure V F') (F' ≃ₐ[F] F') where
  isInvariant b hb := by
    have hfix : ∀ σ : F' ≃ₐ[F] F', σ (b : F') = b := fun σ => congrArg Subtype.val (hb σ)
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed _).2 hfix)
    have hyi : IsIntegral V y := by
      refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom V F F')
        (algebraMap F F').injective).1 ?_
      change IsIntegral V (algebraMap F F' y)
      rw [hy]; exact isInt V b
    obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := F)).1 hyi
    refine ⟨a, Subtype.ext ?_⟩
    change algebraMap F F' (algebraMap V F a) = _
    rw [ha, hy]

end PlaceCenterApproximation
end G
end PadicSections
