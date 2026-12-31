import Mathlib
import ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
import ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EfAuto.AlgebraicModule
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

def F1Cone : Prop :=
  ∀ (R 𝕋 F : Type) [CommRing R] [CommRing 𝕋] [CommRing F] [IsDomain F] (θ : 𝕋 →+* F)
    (Y Y' : ArtinAllFields.OperatorCalculus.Cx R) (f : Y ⟶ Y') (a : 𝕋 →+* End Y) (a' : 𝕋 →+* End Y') (c : 𝕋 →+* End (mappingCone f)),
    (∀ t, mappingCone.inr f ≫ c t = a' t ≫ mappingCone.inr f) →
    (∀ t, c t ≫ (mappingCone.triangle f).mor₃ = (mappingCone.triangle f).mor₃ ≫ (CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx R) (1 : ℤ)).map (a t)) →
    ArtinAllFieldsProofs.EfAuto.Absent Y ⇑a ⇑θ → ArtinAllFieldsProofs.EfAuto.Absent Y' ⇑a' ⇑θ → ArtinAllFieldsProofs.EfAuto.Absent (mappingCone f) ⇑c ⇑θ

def NullAt {R : Type} [CommRing R] {Y : ArtinAllFields.OperatorCalculus.Cx R} (u : Y ⟶ Y) (k : ℤ) : Prop :=
  ∃ (h₁ : Y.X k ⟶ Y.X (k - 1)) (h₂ : Y.X (k + 1) ⟶ Y.X k), u.f k = Y.d k (k + 1) ≫ h₂ + h₁ ≫ Y.d (k - 1) k

end ArtinAllFieldsProofs.EfAuto.AlgebraicModule
