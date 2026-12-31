import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.RiemannRochSpaceGrowth
import AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence

namespace PadicSections
namespace V

open B

def FunctionDivisorExists : Prop :=
  ∀ (K FK : Type) [Field K] [Field FK] [Algebra K FK], IsFunField K FK →
    ∀ f : FK, f ≠ 0 → ∃ D : HDiv K FK, IsDivOf K FK f D

end V
end PadicSections
