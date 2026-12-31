import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace
import AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.Sieve.Basic

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace DivisorFunctionExistence

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem deg_sub (A D : B.HDiv ka K) : (A - D).deg = A.deg - D.deg := by
  have h := divisor_deg_add₁₅ (A - D) D
  rw [sub_add_cancel] at h
  omega

theorem e_apply (b : ℕ) (Z : Finset (B.HPlace ka K)) (v : B.HPlace ka K) :
    (b • fD Z) v = if v ∈ Z then (b : ℤ) else 0 := by
  rw [Finsupp.smul_apply, finsetDivisor_apply]
  split_ifs <;> simp

end DivisorFunctionExistence

open FunctionFieldLFunctionRoots

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
