import Mathlib
import ArtinConjecture.GaloisFields.Statements.CochainOperators.StabilisersShapiro
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open CategoryTheory CategoryTheory.Limits
def LevelStabiliserTypeFPInfinity : Prop := ∀ (B : Base) (D : Datum B) (n cc : ℕ) (g : FiniteAdelicGL₁₁ D), 1 ≤ cc → HasTorsionFreeLocalFactor (LevelSubgroup D n cc) →
  ∃ (_ : IntegralDuality.FiniteFreeGroupRingResolution (arithmeticStabiliser D (LevelSubgroup D n cc) g) PUnit) (nn : ℕ), ∀ (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N]
    (ρ : Representation Λ (arithmeticStabiliser D (LevelSubgroup D n cc) g) N) (j : ℕ), nn < j → Subsingleton (groupCohomology (Rep.of ρ) j)
def L5Hom2 : Prop := ∀ (Γ : Type) [Group Γ] (Fr : IntegralDuality.FiniteFreeGroupRingResolution Γ PUnit) (nn : ℕ),
  (∀ (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N) (j : ℕ), nn < j →
    Subsingleton (groupCohomology (Rep.of ρ) j)) →
  ∀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R Γ M),
  ∃ C : CochainComplex (ModuleCat R) ℕ, (∀ k, nn < k → IsZero (C.X k)) ∧
    (∀ k, ∃ (s : C.X k →ₗ[R] (Fin (Fr.m k) → M)) (t : (Fin (Fr.m k) → M) →ₗ[R] C.X k), t ∘ₗ s = LinearMap.id) ∧
    Nonempty (HomotopyEquiv (groupCohomology.inhomogeneousCochains (Rep.of ρ)) C)
end ArtinGalois.Fam
