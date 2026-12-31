import Mathlib
import AnabelianGeometry.Foundations.Families.CurveModels.AbstractModel
import AnabelianGeometry.Foundations.Families.CurveModels.PrincipalDivisorFamilies
import AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.Statements
import AnabelianGeometry.Foundations.Curves.PoleNumbers.PoleOrderDivisors
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import AnabelianGeometry.Foundations.Curves.PointsReconstruction.TrivialDivisorPower
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.VanishingRiemannRochSpace
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem exists_uniformizer_of_isFunField (hF : IsFunField k L) (V : HPlace k L) : ∃ t, IsUnif V t :=
  (PadicSections.V.CBaseT_base k L hF).2.1 V

theorem place_deg_eq_one (hF : IsFunField k L) (V : HPlace k L) : V.deg = 1 :=
  (PadicSections.V.CBaseT_base k L hF).2.2.2.2.2.1 V

end

end HR
end G
end PadicSections
