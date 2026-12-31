import Mathlib
import AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.LocalData

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def CoordinateSeriesVector {g p : ℕ} (js : Fin g × Fin p) : MvPowerSeries (Fin g) k :=
  if (js.2 : ℕ) = 0 then MvPowerSeries.X js.1 else 0

def VariablesIdeal₂ (k : Type) [Field k] (g : ℕ) : Ideal (MvPowerSeries (Fin g) k) :=
  Ideal.span (Set.range fun j => MvPowerSeries.X j)

end G
end PadicSections

end
