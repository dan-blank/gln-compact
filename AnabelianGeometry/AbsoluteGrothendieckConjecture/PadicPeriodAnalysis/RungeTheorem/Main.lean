import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.Runge
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.TaylorProjector

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

universe u v w

theorem rungeDiscUnion_thm (K : Type u) [NontriviallyNormedField K] : rungeDiscUnion.{u, v, w} K :=
  rungeDiscUnion_proof K

theorem taylorProjectorTheorem_thm (K : Type u) [NontriviallyNormedField K] : taylorProjectorTheorem.{u, w} K :=
  taylorProjectorTheorem_proof K

end AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem
