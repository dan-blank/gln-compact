import Mathlib
import AnabelianGeometry.Foundations.NumberFields.OpenSubgroups.PointConditions
import AnabelianGeometry.Foundations.Algebra.PowerSeriesCharts.ChartVariables

noncomputable section

namespace PadicSections
namespace G
namespace MarkedProTwoPresentation

open IsLocalRing Finset
open Classical
open scoped commutatorElement

def Hh {K : Type} [Field K] (l α β : ℤ) : M2 K :=
  !![(l : K), 0; 0, 1] * !![1, (α : K); 0, 1] * !![1, 0; (β : K), 1]

end MarkedProTwoPresentation
end G
end PadicSections
