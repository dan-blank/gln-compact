import Mathlib
import AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerLiftProperties

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

def MonicLiftIsMonic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (om : TeichmullerMapData k p) (q : ℕ) (Fs : Finset k)
    (Fb : Polynomial (Polynomial k)) (κ : ℕ), Fb.Monic → (LevelPolynomialLift om q κ Fs Fb).Monic

end TeichmullerLiftProperties
end G
end PadicSections
