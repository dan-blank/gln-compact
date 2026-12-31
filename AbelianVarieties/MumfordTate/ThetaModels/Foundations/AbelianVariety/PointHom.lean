import AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.EtaleChart
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Computability.ClosureRules

section

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
variable {K F : AlgNumberField}

def IsGeometricHom {A : Variety K} {B : Variety F} (φ : GeometricPoint A →+ GeometricPoint B) :
    Prop :=
  ∃ f : pullback A.X.hom (specMorphism (algebraMap K AlgNumbers)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ specMorphism (algebraMap F AlgNumbers) ∧
    ∀ (P : GeometricPoint A) (s : Spec (.of AlgNumbers) ⟶ pullback A.X.hom
      (specMorphism (algebraMap K AlgNumbers))),
      s ≫ pullback.fst _ _ = P.toSchemeHom → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).toSchemeHom = s ≫ f

attribute [instance] PlaceAbove.prime

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : AlgNumberField}

theorem IsGeometricHom.comp {A : Variety K} {B : Variety F} {C : Variety M}
    {ψ : GeometricPoint B →+ GeometricPoint C}
    {φ : GeometricPoint A →+ GeometricPoint B} (hψ : IsGeometricHom ψ) (hφ : IsGeometricHom φ) :
      IsGeometricHom (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

end Abc.AbelianVariety

end

end
