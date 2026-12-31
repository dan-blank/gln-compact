import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.NonSpecialPlaces

noncomputable section

namespace PadicSections
namespace H

open B

def PlacesDiscreteFiniteDegree : Prop :=
  ∀ (E FE : Type) [Field E] [Field FE] [Algebra E FE], IsFunField E FE →
    ∀ V : HPlace E FE, (∃ t : FE, IsUnif V t ∧
      ∀ h : FE, h ≠ 0 → ∃ n : ℤ, V.1.valuation h = V.1.valuation t ^ n) ∧ 1 ≤ V.deg

end H
end PadicSections
