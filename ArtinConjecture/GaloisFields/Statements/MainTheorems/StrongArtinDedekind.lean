import Mathlib
import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix Pointwise
noncomputable section
namespace ArtinGalois.Top
open DworkFamily.St ArtinGalois.Aut
open LocalCorrespondence (lf)

section artin2
variable {n : ℕ}
def StrongArtin (F : Fld) [NumberField F] (d : ℕ) : Prop := ∀ (n : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ), n ≤ d →
  ArtinRep F ρ → ArtinIrr F ρ → ∃ φ : RamanujanSelberg.G F n → ℂ, RamanujanSelberg.IsCuspForm φ ∧ ArtinExact F ρ φ
end artin2


def ArtinAll : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L]
  (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ), Continuous ρ → (ArtinSatoTate.rep ρ).IsIrreducible → ρ ≠ 1 →
  ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ
def DedekindAll : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K s = g s * dedekindZeta F s
abbrev alg {F K : Fld} (h : F ≤ K) : Algebra F K := (IntermediateField.inclusion h).toRingHom.toAlgebra
def GalQ (F : Fld) : Prop := CharactersWithLocalConditions.GalOver ⊥ F
def W : Prop := ∀ (K : Fld) [NumberField K], Layer K → Inducible K
def one {L : Type} [Field L] [NumberField L] {n : ℕ} (hn : 0 < n) (φ : RamanujanSelberg.G L n → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ) :
  RamanujanSelberg.RealIsobaricSum L := ⟨1, fun _ => ⟨n, hn, φ, hφ⟩, fun _ => 0⟩
def GaloisOverRatIsLayer : Prop := ∀ (F : Fld), FiniteDimensional ℚ F → GalQ F → Layer F
end ArtinGalois.Top
