import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.ComparisonOfDefinitions
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch

namespace PadicSections
namespace K

theorem riemannRoch_algClosed : V.RiemannRochAlgClosed.{0} := riemannRoch_by_repartitions

end K
end PadicSections
