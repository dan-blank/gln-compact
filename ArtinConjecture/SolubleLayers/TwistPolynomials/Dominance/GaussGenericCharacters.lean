import ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.AdditiveCharacters
noncomputable section
namespace ArtinSoluble.G.CharacterDominance
open Iwasawa IsLocalRing
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {v : Place p} {S : Set (Place p)} {g h : 𝔾 p}
  {R R' : Subalgebra C.X.Λ C.O} {B T : Type} [CommRing B] [CommGroup T] {χ χ₀ : C.UnitValuedFunctions} {γ : 𝔾 p → T} {ρ θ : T →* C.Oˣ} {u u' : C.Oˣ}

variable (L) in
def Mul (γ : 𝔾 p → T) : Prop := ∀ g ∈ L, ∀ h ∈ L, γ (g * h) = γ g * γ h
variable (L) in
def Triv (γ : 𝔾 p → T) (H : Subgroup (𝔾 p)) : Prop := ∀ g ∈ H, g ∈ L → γ g = 1
variable [TopologicalSpace T] [IsFiniteZpModule p T]

variable (R ρ) in
structure IsSmallEvaluation (k : Iwasawa R T →+* C.O) : Prop where
  alg : ∀ r, k (algebraMap R _ r) = r
  eq : ∀ t, k (of R t) = ρ t
  small : ∃ R', C.Small R' ∧ ∀ x, k x ∈ R'

end ArtinSoluble.G.CharacterDominance
