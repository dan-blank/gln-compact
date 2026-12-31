import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelation
import AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.Foundations.Curves.FieldMap.Statement
import AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01

namespace PadicSections
namespace G

open PadicSections.B

def PlaceLiesOverPlace : Prop :=
  ∀ (k F F₁ : Type) [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]
    [IsScalarTower k F F₁], FiniteDimensional F F₁ →
    ∀ W : HPlace k F₁, ∃ V : HPlace k F, PlaceLiesOver₂ W V

end G
end PadicSections
