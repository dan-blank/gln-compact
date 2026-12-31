import ArtinConjecture.GaloisFields.Statements.Germs.GermData
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.InertiaProjectorUpToConjugation

def InertiaProjectorFormConjugate (U : At) (V : GermData U) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A]
    (π : (GermOf U V).O →ₐ[U.S.E] A) (ρ : (ℕ → G) → GL (Fin U.B.p) A) : Prop :=
  ∀ i, ∃ (X : GL (Fin U.B.p) A) (e : Matrix (Fin U.B.p) (Fin U.B.p) A),
    IsProj (X * (ρ fun n => (U.Q n).φ i) * X⁻¹) e ∧
    (X * (ρ fun n => (U.Q n).τ i) * X⁻¹).val = 1 + (π ((GermOf U V).δ i) - 1) • e

def JetProjectorUpToConjugation : Prop := ∀ (U : At) (V : GermData U), Jets U V fun _ _ _ _ π => ∀ ρ, IsRhoOf U V π ρ → InertiaProjectorFormConjugate U V π ρ

end ArtinGalois.InertiaProjectorUpToConjugation
