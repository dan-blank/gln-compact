import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.AvatarAboveP
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Euler
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TestFunctionExistence

noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactors
open Z NumberField Classical Dist Flip Filter Topology WithZero
variable {p : ℕ} [Fact p.Prime] {B : Base p} {χ f : GQ → ℂ_[p]} {T : Set QPlace}
  {F : IntermediateField ℚ Qb} [NumberField F] (P : Set (Pl F)) (S S' : Finset (Pl F)) (a : Pl F →₀ ℤ)

def lft (v : Pl F) : QPlace := (place_surjective_of_field F v).choose

@[simp] theorem place_lift (v : Pl F) : pl F (lft v) = v := (place_surjective_of_field F v).choose_spec

variable {P S S'} [IsTotallyComplex F]

variable {η : AutomorphicRepresentationsGL.Hecke F} {κ : (F →+* ℂ) → ℤ}

end ArtinSoluble.C.Zeta.TateFactors
