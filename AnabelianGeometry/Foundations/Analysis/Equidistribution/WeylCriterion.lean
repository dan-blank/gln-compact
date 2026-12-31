import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace WeylCriterionTorus

open Finset Filter Topology MeasureTheory UnitAddTorus

variable {t : ℕ} {Om : ℕ → Type} [∀ n, Fintype (Om n)]

def ev (w : ∀ n, Om n → ℝ) (p : ∀ n, Om n → UnitAddTorus (Fin t)) (n : ℕ)
    (f : C(UnitAddTorus (Fin t), ℂ)) : ℂ :=
  ∑ o, (w n o : ℂ) * f (p n o)

variable {w : ∀ n, Om n → ℝ} {p : ∀ n, Om n → UnitAddTorus (Fin t)}

lemma ev_smul (n : ℕ) (c : ℂ) (f : C(UnitAddTorus (Fin t), ℂ)) : ev w p n (c • f) = c * ev w p n f := by
  simp [ev, Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => by ring

instance probUnitAddCircle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

example : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin t))) := inferInstance

end WeylCriterionTorus
end G
end PadicSections
