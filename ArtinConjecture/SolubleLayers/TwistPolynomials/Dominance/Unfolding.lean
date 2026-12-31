import ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Torus
noncomputable section
namespace ArtinSoluble.G.CharacterDominance
open Iwasawa
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {v : Place p} {S W Q F : Set (Place p)} {g : 𝔾 p}
  {R : Subalgebra C.X.Λ C.O} {B T ι σ : Type} [CommRing B] [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T]
  {χ χ₀ ψ η : C.UnitValuedFunctions} {γ : 𝔾 p → T} {ρ θ : T →* C.Oˣ} {j : Iwasawa R T →+* C.O} {w : ι → Place p}
variable {anti : Prop} {Z : Set (Place p)}

theorem deg_ne_zero (L L' : LimitField p) (v) : deg L L' v ≠ 0 :=
  have : L'.toSubgroup.FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
  Subgroup.FiniteIndex.index_ne_zero

end ArtinSoluble.G.CharacterDominance
