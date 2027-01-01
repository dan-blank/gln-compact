import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.RiemannRochSpaces
import AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01
import AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree
import AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma
import AnabelianGeometry.Foundations.Curves.ReducedDivisors.ShiftedOrders
import AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelationOnLevels
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.UniformizerValue
import AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import AnabelianGeometry.Foundations.Curves.CartierInjectivity.TameDifferentialOrder
import AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms
import AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import AnabelianGeometry.Foundations.OrdinaryCovers.TorsionClasses.InvariantRepresentatives
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.NormOnInvariantClasses
import AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.FrobeniusOnForms
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.DivisibilityFinitenessCount
import AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def FunFieldHasGenus : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → IsFunField k F →
    ∃ g : ℕ, IsGenus k F g

end G
end PadicSections

end
