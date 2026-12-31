import Mathlib
import ArtinConjecture.GaloisFields.Statements.MainTheorems.ExactToClassical
import Functoriality.Statements.Statements.AutomorphicRepresentations.Consistency
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.TopN2
open DworkFamily.St ArtinGalois.Aut ArtinGalois.TopN
open LocalCorrespondence (lf)
def InfPar' : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (φ : RamanujanSelberg.G F n → ℂ), RamanujanSelberg.IsCuspForm φ → Sph φ →
  (∀ (w : InfinitePlace F) (hw : w.IsReal) P, HasRealLocalParameter w hw φ P → ∀ τ : F →+* ℂ, InfinitePlace.mk τ = w →
    ∃ ψ ∈ SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.HasInfinitesimalCharacter τ ψ (AutomorphicRepresentationsGL.pz (AutomorphicRepresentationsGL.restrictRealParameterToComplex P))) ∧
  ∀ (w : InfinitePlace F) (hw : w.IsComplex) P, HasComplexLocalParameter w hw φ P →
    ∃ ψ ∈ SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.HasInfinitesimalCharacter w.embedding ψ (AutomorphicRepresentationsGL.pz P) ∧ RamanujanSelberg.HasInfinitesimalCharacter (ComplexEmbedding.conjugate w.embedding) ψ (AutomorphicRepresentationsGL.antiholomorphicExponents P)
def X2 : Prop := LocalCorrespondence.LLC ∧ AutomorphicRepresentation.Checks ∧ AutomorphicRepresentation.ParameterConsistency ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → AutomorphicRepresentation.WellDefined rec
def LocalComponentsUniqueOf : Prop := X2 → LocUnique
def NParEx : Prop := X2 → ParExists
def NInfPar : Prop := X2 → InfPar'
end ArtinGalois.TopN2
