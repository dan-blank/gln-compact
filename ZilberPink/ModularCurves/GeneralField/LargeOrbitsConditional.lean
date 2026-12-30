import Mathlib
import ZilberPink.ModularCurves.GeneralField.ReductionStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C

noncomputable section

namespace FieldTowerAndLegendreCurveLemmas

open Polynomial IntermediateField

def toMv {r : ℕ} (Ψ : Polynomial (Polynomial Qb)) : MvPolynomial (Fin r ⊕ Fin 2) Qb :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
    (MvPolynomial.X (Sum.inr 1)) Ψ

theorem aeval_toMv {r : ℕ} (v : Fin r ⊕ Fin 2 → ℂ) (Ψ : Polynomial (Polynomial Qb)) :
    MvPolynomial.aeval v (toMv Ψ) = evalEval (v (Sum.inr 0)) (v (Sum.inr 1)) (mapBivariatePolynomial Qb Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
        (MvPolynomial.X (Sum.inr 1)))) =
      (Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (mapBivariatePolynomial Qb) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
            (MvPolynomial.X (Sum.inr 1)))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (mapBivariatePolynomial Qb)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [mapBivariatePolynomial]
        · simp [mapBivariatePolynomial]
      exact RingHom.congr_fun h2 q
    · simp [mapBivariatePolynomial]
  have := RingHom.congr_fun key Ψ
  simpa [toMv, Polynomial.coe_evalEvalRingHom] using this

theorem isIntegral_of_mem_algebraicClosure (z : ℂ) (hz : z ∈ algebraicClosure ℚ ℂ) : IsIntegral ℚ z :=
  (mem_algebraicClosure_iff.1 hz).isIntegral

end FieldTowerAndLegendreCurveLemmas

end

end ZilberPinkModularCurves.C
