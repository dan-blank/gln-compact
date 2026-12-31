import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.FromFunctionField
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerRoots
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedField
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.DivisibleOfFixed
import AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.DifferentialForms.PicardDivisibility
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.ClassMapInjective
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed
import AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.PicardTransport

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
