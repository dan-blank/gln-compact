import Mathlib
import AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.CharacteristicTwoClosure

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset

def Tm : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)]
  (u : {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤}) (g : D W (Sum.inl u)) (ω π : D W (Sum.inl u) → Z2),
  ω ∈ ModTwoCharacters (D W (Sum.inl u)) → π ∈ ModTwoCharacters (D W (Sum.inl u)) → TwoAdicTraceWeights.IsOpenContainingConjugations W → TwoAdicTowerPoints.IsOddPlace u.1 → RealQuadraticModularity.IsFrobeniusAtValuationSubring W g.1.1 u.1 →
  (∀ h ∈ InertiaSet₂ W (Sum.inl u), ω h = 0) →
  iv W (Sum.inl u) (cup ω π) = if ∀ h ∈ InertiaSet₂ W (Sum.inl u), π h = 0 then 0 else ω g

end CharactersAndValuations
end G
end PadicSections
