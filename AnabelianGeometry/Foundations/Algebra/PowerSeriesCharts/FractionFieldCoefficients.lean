import Mathlib
import AnabelianGeometry.Foundations.NumberFields.OpenSubgroups.PointConditions

noncomputable section

namespace PadicSections
namespace G
namespace MarkedProTwoPresentation

open IsLocalRing Polynomial
open Classical
open scoped NNReal

def up (O σ : Type) [CommRing O] : PS σ O →+* PS σ (FractionRing O) :=
  MvPowerSeries.map (algebraMap O (FractionRing O))

end MarkedProTwoPresentation
end G
end PadicSections
