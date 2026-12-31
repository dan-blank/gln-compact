import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.AutomorphicFunction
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

theorem finrank_eq {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hF : B.IsFunField ka K) (hW : WeilDifferentialData ka K g K0 om) (D : B.HDiv ka K) (hD : 2 * g - 2 < D.deg) :
    (Module.finrank ka (B.LSp D) : ℤ) = D.deg + 1 - g := by
  have h := hW.2.2.2.2.2.2.2 D
  have hb := PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hF (K0 - D) (by rw [deg_sub, hW.2.1]; omega)
  rw [hb, finrank_bot] at h
  simpa using h

theorem e_apply (b : ℕ) (Z : Finset (B.HPlace ka K)) (v : B.HPlace ka K) :
    (b • fD Z) v = if v ∈ Z then (b : ℤ) else 0 := by
  rw [Finsupp.smul_apply, finsetDivisor_apply]
  split_ifs <;> simp

end DivisorFunctionExistence

open FunctionFieldLFunctionRoots

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
