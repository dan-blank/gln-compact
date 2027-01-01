import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open IntermediateField

theorem trdeg_eq_one_of_isFunField₂ {k M : Type} [Field k] [Field M] [Algebra k M] (hF : B.IsFunField k M) :
    Algebra.trdeg k M = 1 := by
  obtain ⟨-, ⟨x, hx, hxa⟩, -⟩ := hF
  have hbx : IsTranscendenceBasis k ![x] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr hx, ?_⟩
    rw [show Set.range ![x] = {x} by simp]
    exact (IntermediateField.isAlgebraic_adjoin_iff_top).1 hxa
  rw [← hbx.cardinalMk_eq_trdeg]
  simp

theorem isAlgebraic_adjoin_of_isFunField {k M : Type} [Field k] [Field M] [Algebra k M] (hF : B.IsFunField k M)
    (h : M) (hh : Transcendental k h) : Algebra.IsAlgebraic (IntermediateField.adjoin k {h}) M := by
  have hb : IsTranscendenceBasis k ![h] := by
    apply AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      (algebraicIndependent_iff_transcendental.mpr hh)
    rw [trdeg_eq_one_of_isFunField₂ hF]; simp
  have := hb.isAlgebraic_field
  rwa [show Set.range ![h] = {h} by simp] at this

end KummerReductionSourceData
end G
end PadicSections
