import Mathlib
import ZilberPink.ModularCurvesEffective.Khovanskii.DirectionMajorant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K.KhovanskiiArcs

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ X] in
theorem nice_mono {C : KhovanskiiChain X} {α α' : ℕ} {ξ : X → X →L[ℝ] X} (h : Nice C α ξ) (hα : α ≤ α') :
    Nice C α' ξ := by
  obtain ⟨ρ, h1, h2⟩ := h.existsProperExhaustion
  exact ⟨h.smooth, h.bij, fun g hg e => .mono hα (h.frame g hg e), ⟨ρ, .mono hα h1, h2⟩, h.sep⟩

end ModularCurvesEffective.K.KhovanskiiArcs
