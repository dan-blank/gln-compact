import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch

namespace PadicSections
namespace K

theorem riemann_roch_any_char : V.RiemannRochAlgClosed.{0} := by
  intros; apply _root_.PadicSections.K.riemannRoch_by_repartitions <;> assumption

end K
end PadicSections
