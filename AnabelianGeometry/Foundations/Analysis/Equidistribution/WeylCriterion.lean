import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace WeylCriterionTorus

open Finset Filter Topology MeasureTheory UnitAddTorus

variable {t : ℕ} {Om : ℕ → Type} [∀ n, Fintype (Om n)]

variable {w : ∀ n, Om n → ℝ} {p : ∀ n, Om n → UnitAddTorus (Fin t)}

instance probUnitAddCircle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

example : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin t))) := inferInstance

end WeylCriterionTorus
end G
end PadicSections
