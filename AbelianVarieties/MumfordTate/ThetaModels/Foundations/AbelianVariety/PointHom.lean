import AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.EtaleChart
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Computability.ClosureRules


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
