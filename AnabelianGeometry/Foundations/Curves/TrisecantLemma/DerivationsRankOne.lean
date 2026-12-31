import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections.G.DerivationTranscendenceDegreeOne

variable {k F M : Type} [Field k] [Field F] [Algebra k F] [Field M]

theorem trdeg_one (hF : PadicSections.B.IsFunField k F) : Algebra.trdeg k F = 1 := by
  obtain ⟨-, ⟨x, hx, hxa⟩, -⟩ := hF
  have hbx : IsTranscendenceBasis k ![x] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr hx, ?_⟩
    rw [show Set.range ![x] = {x} by simp]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 hxa
  simpa [eq_comm] using hbx.lift_cardinalMk_eq_trdeg
