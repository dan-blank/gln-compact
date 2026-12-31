import Mathlib
import AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.PrimesAndOrbits

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoCohomologyClasses

open Classical Module Submodule Finset NumberField
open CharactersAndValuations (Z2 ModTwoCharacters IsLocallyConstantTwoCocycle IsLocallyConstantCoboundary₂ cup AlgebraicClosurePlace SO D InertiaSet₂ IsOrbitRepresentativeSet PS RealPlacesOf dg FixedFieldPrimesAndOrbits)

def kc (H : Subgroup (HE.GK ℚ)) (δ : HE.Cl ℚ) : H → Z2 := fun g => if g.1 δ = δ then 0 else 1

def R2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal →
  ∀ e : ℕ, (2 : 𝓞 F) ∈ 𝔭 ^ e → (2 : 𝓞 F) ∉ 𝔭 ^ (e + 1) →
    (powMonoidHom 2 : (𝓞 F ⧸ 𝔭 ^ (2 * e + 1))ˣ →* (𝓞 F ⧸ 𝔭 ^ (2 * e + 1))ˣ).range.index =
      2 * Ideal.absNorm 𝔭 ^ e

end ModTwoCohomologyClasses
end G
end PadicSections
