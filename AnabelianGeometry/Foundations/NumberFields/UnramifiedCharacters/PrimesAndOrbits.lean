import Mathlib
import AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.CharacteristicTwoClosure

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset

def FixedFieldPrimesAndOrbits : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  (∀ u : ValuationSubring (HE.Cl ℚ), u ≠ ⊤ → (RealQuadraticModularity.pu W u).IsMaximal ∧ ∃ g ∈ W, RealQuadraticModularity.IsFrobeniusAtValuationSubring W g u) ∧
  (∀ 𝔮 : Ideal (NumberField.RingOfIntegers (RealQuadraticModularity.Fx W)), 𝔮.IsMaximal → ∃ u, u ≠ ⊤ ∧ RealQuadraticModularity.pu W u = 𝔮) ∧
  ∀ u u' : ValuationSubring (HE.Cl ℚ), u ≠ ⊤ → u' ≠ ⊤ →
    (RealQuadraticModularity.pu W u = RealQuadraticModularity.pu W u' ↔ ∃ g ∈ W, HE.act g u = u')

end CharactersAndValuations
end G
end PadicSections
