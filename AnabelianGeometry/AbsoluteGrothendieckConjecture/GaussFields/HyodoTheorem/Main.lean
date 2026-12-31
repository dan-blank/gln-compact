import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Part02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Part03
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.Tower
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.AlgebraicDensity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CommutatorCochain

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

theorem hyodoKummerIndependenceUniform_thm : HyodoKummerIndependenceUniform.{0} := by
  intro p _ N r0
  exact ⟨(N : ℝ) + 2 - Real.logb p r0, fun CC _ _ _ _ _ S hN hr =>
    HyB_unif_of_inputs_thm p N r0 CC S hN hr (AbsoluteGrothendieck.GaussFields.KummerTowerAverages.R6_thm S)
      (fun ε r κ hK => axLemmaTowerLimit_of_isKummerData S ε r κ hK)⟩

theorem cupSymmetryBound_thm : cupSymmetryBound.{0} := by
  intro p _ CC _ _ _ _ _ S
  exact cupSymmetryBoundOfInputs_thm p CC S (AbsoluteGrothendieck.GaussFields.KummerTowerAverages.R6_thm S)
    (fun ε r κ hK => ⟨axLemmaTowerLimit_of_isKummerData S ε r κ hK,
      almostTraceOfTraceLemma_thm AbsoluteGrothendieck.GaussFields.AlmostPurity₂.almostPurity_holds p CC S ε r κ hK⟩)

theorem kummerLogDerivCoboundary_thm : kummerLogDerivCoboundary.{0} := by
  intro p _ CC _ _ _ _ _ S
  exact kummerLogDerivOfAxLemma_thm p CC S (axLemmaBaseField_holds S)

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
