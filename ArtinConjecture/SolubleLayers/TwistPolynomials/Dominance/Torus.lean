import ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.GaussGenericCharacters
import ArtinConjecture.SolubleLayers.TwistPolynomials.Congruences
noncomputable section
namespace ArtinSoluble.G.CharacterDominance
open Iwasawa
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {v : Place p} {S W Q F : Set (Place p)} {g : 𝔾 p}
  {R : Subalgebra C.X.Λ C.O} {B T ι σ : Type} [CommRing B] [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T]
  {χ χ₀ ψ η : C.UnitValuedFunctions} {γ : 𝔾 p → T} {ρ θ : T →* C.Oˣ} {j : Iwasawa R T →+* C.O} {w : ι → Place p}
variable {anti : Prop}

theorem Kind.mono {a S' W'} (k : Kind D L anti S W a) (s : S ⊆ S') (w : W' ⊆ W) : Kind D L anti S' W' a := ⟨k.1.mono s w, k.2⟩

end ArtinSoluble.G.CharacterDominance
