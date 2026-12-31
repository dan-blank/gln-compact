import GaussianModel.QuaternionForms.Statement.Discs

noncomputable section
namespace QuaternionForms
open Quaternion MeasureTheory
open scoped ENNReal

namespace Newton

abbrev SU2 := Metric.sphere (0 : ℍ) 1

variable (H : Subgroup SU2)

abbrev units : Subgroup ℍˣ := H.map (unitSphereToUnits ℍ)

abbrev Cone := ℍˣ ⧸ units H

def potential [CompactSpace H] (a b : Cone H) : ℝ≥0∞ :=
  letI := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  ∫⁻ h : H, (‖(a.out : ℍ) - b.out * (h : ℍ)‖ₑ ^ 2)⁻¹ ∂Measure.haarMeasure ⊤

end Newton

end QuaternionForms
