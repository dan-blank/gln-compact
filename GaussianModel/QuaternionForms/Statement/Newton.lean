import GaussianModel.QuaternionForms.Statement.Discs

noncomputable section
namespace QuaternionForms
open Quaternion MeasureTheory
open scoped ENNReal

namespace Newton

abbrev SU2 := Metric.sphere (0 : ℍ) 1

variable (H : Subgroup SU2)

abbrev units : Subgroup ℍˣ := H.map (unitSphereToUnits ℍ)

abbrev Cone := ℍˣ ⧸ units H

end Newton

end QuaternionForms
