import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.Reduction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.AutomorphismExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.AlmostPerfect
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Main

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.AlmostPurity₂

theorem almostTraceOfTraceLemmaAndIsometry_thm : almostTraceOfTraceLemmaAndIsometry := by
  intro p _ CC _ _ _ _ _ S hAP hP hI ε r κ hK
  exact use_of_trace_lemma S hAP κ r (hP ε r κ hK) (hI ε r κ hK) (constantFieldProperties_thm p CC S)
    (kummerKernelEqRootStabilizer_thm p CC S ε r κ hK) (rootFieldAutExtends_thm p CC S ε r κ hK)

theorem almostTraceOfTraceLemma_of_Isom (hI : rootFieldAutIsometric) : almostTraceOfTraceLemma := by
  intro hAP p _ CC _ _ _ _ _ S ε r κ hK
  exact almostTraceOfTraceLemmaAndIsometry_thm p CC S hAP (fun ε r κ hK => rootFieldPthPowerProperty_holds p CC S ε r κ hK)
    (fun ε r κ hK => hI p CC S ε r κ hK) ε r κ hK

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
