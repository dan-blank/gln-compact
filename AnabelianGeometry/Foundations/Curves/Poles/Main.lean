import Mathlib
import AnabelianGeometry.Foundations.Curves.Poles.Part01
import AnabelianGeometry.Foundations.Curves.Poles.Combination
import AnabelianGeometry.Foundations.Curves.Poles.Part02
import AnabelianGeometry.Foundations.Curves.Poles.PolynomialRelation

namespace PadicSections
namespace G
namespace UltralimitFunctionField

theorem relation_hypothesis_holds (g : ℤ) : HypRel g := relation_hypothesis_of_boundedBivariateRelation plane_relation_exists g

end UltralimitFunctionField
end G
end PadicSections
