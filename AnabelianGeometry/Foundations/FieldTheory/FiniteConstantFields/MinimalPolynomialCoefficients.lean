import Mathlib
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Constants
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.FrobeniusOrbits

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusAutomorphismLift

open Polynomial HE ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

instance algL (L₀ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) :
    Algebra.IsAlgebraic L₀ (RatFuncZModClosure p) :=
  Algebra.IsAlgebraic.tower_top (K := RatFunc (ZMod p)) L₀

instance normL (L₀ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) : Normal L₀ (RatFuncZModClosure p) :=
  haveI : IsAlgClosure L₀ (RatFuncZModClosure p) := ⟨inferInstance, algL p L₀⟩
  IsAlgClosure.normal L₀ (RatFuncZModClosure p)

end FrobeniusAutomorphismLift
end G
end PadicSections
