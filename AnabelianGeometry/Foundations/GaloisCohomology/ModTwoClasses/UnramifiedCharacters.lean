import Mathlib
import AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.GysinSequence
import AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.KummerCharacter

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoCohomologyClasses

open Classical Module Submodule Finset NumberField
open CharactersAndValuations (Z2 ModTwoCharacters IsLocallyConstantTwoCocycle IsLocallyConstantCoboundary₂ cup AlgebraicClosurePlace SO D InertiaSet₂ IsOrbitRepresentativeSet PS RealPlacesOf dg FixedFieldPrimesAndOrbits H1 OffOrbits CharacterKernelSubgroup₃ rs rs1 iv N3)

def P2 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  ∀ a ∈ ModTwoCharacters W, a ≠ 0 → ∀ S, IsOrbitRepresentativeSet W S → ∃ S', IsOrbitRepresentativeSet (CharacterKernelSubgroup₃ W a) S' ∧ (∀ v, OffOrbits W S v ↔ OffOrbits (CharacterKernelSubgroup₃ W a) S' v) ∧
    ∑ v ∈ S', finrank Z2 (ModTwoCharacters (D (CharacterKernelSubgroup₃ W a) v)) + 2 * #{v ∈ S | rs1 W v a ≠ 0} =
      2 * ∑ v ∈ S, finrank Z2 (ModTwoCharacters (D W v))

end ModTwoCohomologyClasses
end G
end PadicSections
