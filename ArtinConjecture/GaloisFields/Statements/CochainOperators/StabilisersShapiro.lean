import Mathlib
import ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
import Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.FiniteKernels
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open CategoryTheory CategoryTheory.Limits
section l5
variable {B : Base} (D : Datum B)
def arithmeticStabiliser (U : Subgroup (FiniteAdelicGL₁₁ D)) (g : FiniteAdelicGL₁₁ D) : Subgroup (GL (Fin D.N) D.K) :=
  U.comap ((MulAut.conj g⁻¹).toMonoidHom.comp (iK D))
def stabMap (U : Subgroup (FiniteAdelicGL₁₁ D)) (g : FiniteAdelicGL₁₁ D) : arithmeticStabiliser D U g →* U :=
  (((MulAut.conj g⁻¹).toMonoidHom.comp (iK D)).comp (arithmeticStabiliser D U g).subtype).codRestrict U (fun γ => γ.2)
def stabRep {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M)
    (g : FiniteAdelicGL₁₁ D) : Representation R (arithmeticStabiliser D U g) M := ρ.comp (stabMap D U g)
end l5
def DoubleCosetSpaceFinite : Prop := ∀ (B : Base) (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)), IsOpen (U : Set (FiniteAdelicGL₁₁ D)) → IsCompact (U : Set (FiniteAdelicGL₁₁ D)) →
  ∃ (r : ℕ) (g : Fin r → FiniteAdelicGL₁₁ D), ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u
def ShapiroStabiliserDecomposition : Prop := ∀ (B : Base) (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) (r : ℕ) (g : Fin r → FiniteAdelicGL₁₁ D)
  {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M),
  (∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u) → (∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j) →
  Nonempty (HomotopyEquiv (LevelCochainComplex₃ D U ρ) (∐ fun i : Fin r => groupCohomology.inhomogeneousCochains (Rep.of (stabRep D U ρ (g i)))))
end ArtinGalois.Fam
