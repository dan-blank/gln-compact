import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Defs
import AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Basic
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Defs
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree

namespace PadicSections
namespace K

open B V

section D0

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem riemannRochSpace_mono₈ {X Y : HDiv k F} (h : X ≤ Y) : LSp X ≤ LSp Y := by
  rw [riemannRochSpace_eq_riemannRochSubspace₂, riemannRochSpace_eq_riemannRochSubspace₂]
  exact PadicSections.K.RiemannRochSubspace₂.riemannRochSubspace_mono h

end D0

end K
end PadicSections
