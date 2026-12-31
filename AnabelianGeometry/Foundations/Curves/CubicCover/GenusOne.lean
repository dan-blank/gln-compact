import Mathlib
import AnabelianGeometry.Foundations.Curves.CubicCover.BranchFunction
import AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import AnabelianGeometry.Foundations.Curves.ReductionDescent.KummerStepGenus
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.GenusZero
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G
namespace ExG1CurveB

open B ExG1CurveA Polynomial

variable (k : Type) [Field k]

def CubicCoverPolynomial : Polynomial (RatFunc k) := X ^ 3 - C (fx k)

theorem irreducible_Pc : Irreducible (CubicCoverPolynomial k) := X_pow_sub_C_irreducible_of_prime Nat.prime_three branchFunction_not_cube

instance CubicCoverPolynomialIrreducible : Fact (Irreducible (CubicCoverPolynomial k)) := ⟨irreducible_Pc k⟩

variable {k} [IsAlgClosed k] (h3 : (3 : k) ≠ 0)
include h3

end ExG1CurveB
end G
end PadicSections
