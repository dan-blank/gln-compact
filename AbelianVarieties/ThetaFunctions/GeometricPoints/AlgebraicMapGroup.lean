import AbelianVarieties.ThetaFunctions.Assembly.Action
import AbelianVarieties.ThetaFunctions.GeometricPoints.OpenStabilizer
import AbelianVarieties.ThetaFunctions.GeometricPoints.StructureMorphism

namespace ThetaGeometricPoints

open NumberField Five CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : Fld}

theorem IsAlg.comp {A : AbVar K} {B : AbVar F} {C : AbVar M} {ψ : Geo B →+ Geo C}
    {φ : Geo A →+ Geo B} (hψ : IsAlg ψ) (hφ : IsAlg φ) : IsAlg (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

end ThetaGeometricPoints
