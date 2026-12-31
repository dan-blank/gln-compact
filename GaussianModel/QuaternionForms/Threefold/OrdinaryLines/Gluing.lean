import GaussianModel.QuaternionForms.Walls.Brackets.Main

noncomputable section
namespace QuaternionForms.Walls.Brackets
open Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false

variable {X F : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ENNReal)} [Boxed H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {L L' : (X → ℝ) → F} {U : Set X} {φ ψ f : X → ℝ}

variable (H) in
structure IsAdditive (A : (φ f : X → ℝ) → F) (U : Set X) : Prop where
  measure (f : X → ℝ) : IsMeasureOn (A · f) {x ∈ U | SmoothAt H f x}
  sum {κ : Type} [Fintype κ] {φ f : X → ℝ} (h : κ → X → ℝ) : TestOn U φ → (∀ a, SmoothOn H (h a) (tsupport φ)) →
    (∀ x ∈ tsupport φ, f =ᶠ[boxes H x] fun y => ∑ a, h a y) → A φ f = ∑ a, A φ (h a)

namespace IsAdditive
variable {A : (φ f : X → ℝ) → F} (a : IsAdditive H A U)
include a

theorem zero (t : TestOn U φ) (h : ∀ x ∈ tsupport φ, f =ᶠ[boxes H x] 0) : A φ f = 0 := a.sum (κ := Empty) nofun t nofun h

end IsAdditive
end QuaternionForms.Walls.Brackets
