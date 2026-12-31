import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedStatement
import Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.GlobalStatements
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing
variable {n l : ℕ} [Fact l.Prime]
def IsLatticeInAttachedGaloisRep (π : FC n) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (ρ : Rep n (Ol l)) : Prop :=
  IsRep (Gal π.k) ρ ∧ IsSemisimpleOn₂ (Gal π.k) (gen ρ) ∧
    ∀ P hP, (l : Zb) ∉ P → wdPar (π.pt P hP) ι (fun g => (gen ρ g).val) = π.normalizedTwistParameter P hP
def IsPolarizedPair₃ (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) : Prop :=
  IsConjugateDualPair π F χ ∧ (IsCMField π.k → ∀ v, χ.re v (-1) = (-1) ^ n)
section
variable {A : Type} [Field A]
def IsStableSubmodule₃ (H : Subgroup G) (r : Rep n A) (V : Submodule A (Fin n → A)) : Prop :=
  ∀ g ∈ H, ∀ v ∈ V, (r g).val *ᵥ v ∈ V
def IsSemisimplificationOn (H : Subgroup G) (r s : Rep n A) : Prop := ∃ (X : GL (Fin n) A) (b : Fin n → ℕ),
  (∀ g ∈ H, (X * r g * X⁻¹).val.BlockTriangular b ∧
    ∀ i j, (s g).val i j = if b i = b j then (X * r g * X⁻¹).val i j else 0) ∧
  ∀ V, IsStableSubmodule₃ H s V → ∃ V', IsStableSubmodule₃ H s V' ∧ IsCompl V V'
end
def IsPolarizedAutomorphicPair (F : Fld) (π : FC n) (ι : Ql l ≃+* ℂ) (ρ : Rep n (Ol l)) (μ : G → Ql l) : Prop :=
  ∃ (_ : NumberField F) (χ : Hecke F) (ν : G → Ql l), π.π.IsRegularAlgebraic ∧ IsPolarizedPair₃ π F χ ∧ IsGaloisCharacterOfHecke ι χ ν ∧ IsGal0 π l ι ρ ∧
    ∀ g ∈ Gal F, μ g = eps l g ^ (1 - (n : ℤ)) * ν g
def PDg (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol l)) : Prop :=
  ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ IsDiagonalizableLift phD k' P ρ
def RegAt (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol l)) : Prop := ∃ h, PadicHodge.deRhamWithHodgeTateWeights n l k P ρ h ∧ Regular n P h
def PotDiagonalizableLevelPotPrimeToL (π : FC n) (ρ : Rep n (Ol l)) : Prop :=
  π.LevelPotentiallyPrimeTo l ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PDg π.k P ρ
def AutBarP (F k : Fld) (ι : Ql l ≃+* ℂ) (rb : Rep n (kl l)) (μb : G → kl l) : Prop :=
  ∃ (π : FC n) (ρ : Rep n (Ol l)) (μ' : G → Ql l) (s : Rep n (kl l)), π.k = k ∧ IsPolarizedAutomorphicPair F π ι ρ μ' ∧
    (π.IsIotaOrdinary l ι ∨ PotDiagonalizableLevelPotPrimeToL π ρ) ∧ IsSemisimplificationOn (Gal k) (red ρ) s ∧ Iso (Gal k) rb s ∧ IsResidualCharacter F μ' μb
def IsAlgebraicGaloisCharacter (F : Fld) (μ : G → Ql l) : Prop := ∃ M : Rep 1 (Ol l), IsRep (Gal F) M ∧ IsAlgebraicGaloisRep F M ∧
  ∀ g ∈ Gal F, μ g = (gen M g).val 0 0
def Hecke.Unr {K : Type} [Field K] [NumberField K] (χ : Hecke K) (v : AdelicSymplecticBasics.Pl K) : Prop :=
  ∀ u : (AdelicSymplecticBasics.Fv K v)ˣ, ‖(u : AdelicSymplecticBasics.Fv K v)‖ = 1 → χ.loc v u = 1
def rationalityField {H : Type} [Group H] (ρ : Rp H) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {a | ∀ σ : ℂ ≃+* ℂ, IsAutC σ ρ ρ → σ a = a}
end AutomorphicRepresentationsGL
end
end
