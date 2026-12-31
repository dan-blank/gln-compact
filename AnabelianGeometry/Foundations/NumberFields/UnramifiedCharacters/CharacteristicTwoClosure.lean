import Mathlib
import AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.CharacterRank

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset
open scoped TensorProduct commutatorElement

def CharacterKernelSubgroup₃ (W : Subgroup (HE.GK ℚ)) (π : W → Z2) : Subgroup (HE.GK ℚ) :=
  Subgroup.closure {g | ∃ h : g ∈ W, π ⟨g, h⟩ = 0}

def dg (W : Subgroup (HE.GK ℚ)) : AlgebraicClosurePlace → ℕ
  | .inl u => ((D W (Sum.inl u)).map W.subtype).relIndex (ValuationStabilizer u.1)
  | .inr _ => 1

instance Subgroup_normal_instance (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) : (UnramifiedOffOrbitsKernel W S).Normal :=
  Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun h => h.1

end CharactersAndValuations
end G
end PadicSections
