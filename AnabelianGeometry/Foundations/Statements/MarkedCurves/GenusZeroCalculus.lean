import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroFamily
import AnabelianGeometry.Foundations.Families.CurveModels.PositiveGenusReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

open ProjectiveLineFamily

def ExistsPlaceOverPoint : Prop := ∀ (k : Type) [Field k] (x : Option k), ∃ V : B.HPlace k (RatFunc k), OverPt x V

def PlaceOverPointUnique : Prop := ∀ (k : Type) [Field k] (x : Option k) (V V' : B.HPlace k (RatFunc k)),
  OverPt x V → OverPt x V' → V = V'

end HR
end G
end PadicSections
