import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.FrobeniusOnConstants
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.Main
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Descent
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Lattice
import AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.Main
import AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.MatrixRepresentation
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ExG1CurveA

open B HR

variable {k : Type} [Field k]

def fx (k : Type) [Field k] : RatFunc k := RatFunc.X * (RatFunc.X - algebraMap k (RatFunc k) 1)

theorem fx_eq : fx k = algebraMap (Polynomial k) (RatFunc k)
    (Polynomial.X * (Polynomial.X - Polynomial.C 1)) := by
  rw [fx, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem branchFunction_ne_zero : fx k ≠ 0 := by
  rw [fx_eq]
  refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).2 ?_
  exact mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1)

theorem branchFunction_not_cube : ∀ b : RatFunc k, b ^ 3 ≠ fx k := by
  intro b hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact branchFunction_ne_zero (by rw [← hb]; ring)
  have h1 := congrArg RatFunc.intDegree hb
  rw [show b ^ 3 = b * b * b by ring, RatFunc.intDegree_mul (mul_ne_zero hb0 hb0) hb0,
    RatFunc.intDegree_mul hb0 hb0, fx_eq, RatFunc.intDegree_polynomial] at h1
  have h2 : (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))).natDegree = 2 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1),
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  rw [h2] at h1
  omega

end ExG1CurveA
end G
end PadicSections
