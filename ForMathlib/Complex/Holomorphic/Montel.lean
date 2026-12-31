import ForMathlib.Topology.Ultralimit

open Asymptotics Filter Metric Set Topology

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {U : Set E} {ι : Type*} {l : Filter ι} {f : ι → E → F} {g : E → F} {c : E}

def IsLocallyBoundedFamily (f : ι → E → F) (l : Filter ι) (U : Set E) : Prop :=
  ∀ z ∈ U, ∃ V ∈ 𝓝 z, ∃ M : ℝ, ∀ᶠ i in l, DifferentiableOn ℂ (f i) V ∧ ∀ y ∈ V, ‖f i y‖ ≤ M

variable [FiniteDimensional ℂ E]

variable [CompleteSpace F] {b : E → ℝ}

end SeveralVariables
