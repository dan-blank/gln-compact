import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.SubgroupTowers
import AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.Foundations.Curves.ConstantField.FrobeniusFixedSubfield
import AnabelianGeometry.Foundations.Curves.ConstantField.AlgebraicClosure

noncomputable section
namespace PadicSections
namespace G

open ConstantElementsSubfield ConstantsAlgebraicClosure

theorem charP_algebraicClosure_ringChar {ka K : Type} [Field ka] [Field K] [Algebra ka K] :
    CharP (AlgebraicClosure K) (ringChar ka) :=
  charP_of_injective_algebraMap (algebraMap ka (AlgebraicClosure K)).injective _

end G
end PadicSections
