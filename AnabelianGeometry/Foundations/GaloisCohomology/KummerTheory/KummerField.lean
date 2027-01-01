import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionFieldStatement
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedField
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.TameInertiaElement
import AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.RiemannRochResidueMaps
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE

variable {K : Type} [Field K]

def ConstantsAndKummerRootField (p : ℕ) (y : Cl K) : Subfield (Cl K) :=
  Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ {y})

theorem closureConstantField_le₂ (p : ℕ) (y : Cl K) : ClosureConstantField (K := K) p ≤ ConstantsAndKummerRootField p y := fun x hx =>
  Subfield.subset_closure (Or.inl (Or.inr hx))

end KummerConstantField
end G
end PadicSections
