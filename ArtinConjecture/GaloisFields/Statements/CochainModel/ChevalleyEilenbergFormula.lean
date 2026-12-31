import ArtinConjecture.GaloisFields.Statements.CochainModel.ChevalleyEilenbergDifferential
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def abstractChevalleyEilenbergPairTerm {L W : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W] (b : L → L → L) :
    (k : ℕ) → (L [⋀^Fin k]→ₗ[ℂ] W) → (Fin (k + 1) → L) → W
  | 0, _, _ => 0
  | k' + 1, ω, X => ∑ i : Fin (k' + 2), ∑ m : Fin (k' + 2), if i < m then
      ((-1 : ℂ) ^ ((i : ℕ) + (m : ℕ))) • ω (Fin.cons (b (X i) (X m))
        (Fin.removeNth ⟨(m : ℕ) - 1, by have := m.isLt; omega⟩ (Fin.removeNth i X))) else 0
def chevalleyEilenbergValue {L W : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W] (b : L → L → L)
    (a : L → W →ₗ[ℂ] W) (k : ℕ) (ω : L [⋀^Fin k]→ₗ[ℂ] W) (X : Fin (k + 1) → L) : W :=
  (∑ i : Fin (k + 1), ((-1 : ℂ) ^ (i : ℕ)) • a (X i) (ω (Fin.removeNth i X))) + abstractChevalleyEilenbergPairTerm b k ω X
def DerivedRepBracket : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V),
  IsArchimedeanExtension D j σ ρi →
  (∀ (Z : ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V), ∃ ℓ' : Module.Dual ℂ V, ∀ v, dRho D ρi Z v ℓ = ℓ' v) ∧
  (∀ (Z : ComplexLieAlgebraCoordinates D) (v : V) (ℓ ℓ' : Module.Dual ℂ V), dRho D ρi Z v (ℓ + ℓ') = dRho D ρi Z v ℓ + dRho D ρi Z v ℓ') ∧
  (∀ (Z : ComplexLieAlgebraCoordinates D) (v : V) (c : ℂ) (ℓ : Module.Dual ℂ V), dRho D ρi Z v (c • ℓ) = c * dRho D ρi Z v ℓ) ∧
  ∀ (Z Z' : ComplexLieAlgebraCoordinates D) (ℓ ℓZ ℓZ' : Module.Dual ℂ V), (∀ v, dRho D ρi Z v ℓ = ℓZ v) → (∀ v, dRho D ρi Z' v ℓ = ℓZ' v) →
    ∀ v, dRho D ρi Z' v ℓZ - dRho D ρi Z v ℓZ' = dRho D ρi (complexLieBracket D Z Z') v ℓ
end ArtinGalois.HarmonicFormComparison
