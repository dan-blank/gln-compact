import Mathlib
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.JInvariant.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C

open Polynomial

noncomputable section

instance isAlgClosed_algebraicClosure_rat : IsAlgClosed Qb :=
  (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

def mapBivariatePolynomial (k : Type) [Field k] [Algebra k ℂ] :
    Polynomial (Polynomial k) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap k ℂ))

def RationalAdjoinTuple {r : ℕ} (t : Fin r → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range t)

def C1 : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), Transcendental K y →
    ∀ m : ℤ, ∃ σ : ℂ →ₐ[K] ℂ, σ y = y + (m : ℂ)

def CoefficientSpanDescent : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (Φ : Polynomial (Polynomial ℂ)),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial k)),
      LinearIndependent k b ∧ Φ = ∑ j, C (C (b j)) * mapBivariatePolynomial k (Ψ j)

def ModularPolynomialDecomposition : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ Φ : Polynomial (Polynomial ℂ),
    (∀ x y : ℂ, evalEval x y Φ = 0 ↔ ModRel N x y) →
      ∀ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial Qb)),
        LinearIndependent Qb b → Φ = ∑ j, C (C (b j)) * mapBivariatePolynomial Qb (Ψ j) →
          ∀ x y : ℂ, ModRel N x y ↔ ∀ j, evalEval x y (mapBivariatePolynomial Qb (Ψ j)) = 0

def C3 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (q : ℕ) (Ψ : Fin q → Polynomial (Polynomial Qb)),
    ∀ x y : ℂ, ModRel N x y ↔ ∀ j, evalEval x y (mapBivariatePolynomial Qb (Ψ j)) = 0

def ModularRelAlgebraic : Prop :=
  ∀ (N : ℕ) (x y : ℂ), ModRel N x y → IsAlgebraic ℚ x → IsAlgebraic ℚ y

def G0a : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Algebra K ℂ]
    (ι ι' : F →ₐ[K] ℂ), ∃ σ : ℂ →ₐ[K] ℂ, σ.comp ι = ι'

def G0b : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), IsAlgebraic K y →
    (∀ σ : ℂ →ₐ[K] ℂ, σ y = y) → y ∈ Set.range (algebraMap K ℂ)

def G0 : Prop := G0a ∧ G0b

theorem evalEval_mapBivariatePolynomial (k : Type) [Field k] [Algebra k ℂ] (x y : k)
    (p : Polynomial (Polynomial k)) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (mapBivariatePolynomial k p) = algebraMap k ℂ (evalEval x y p) := by
  unfold mapBivariatePolynomial
  rw [Polynomial.coe_mapRingHom]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval, eval_monomial, eval_map]

theorem descPoint (k : Type) [Field k] [Algebra k ℂ] {q : ℕ} (b : Fin q → ℂ)
    (Ψ : Fin q → Polynomial (Polynomial k)) (hb : LinearIndependent k b) (x y : k) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * mapBivariatePolynomial k (Ψ j)) = 0 ↔
      ∀ j, evalEval x y (Ψ j) = 0 := by
  have hsum : evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * mapBivariatePolynomial k (Ψ j)) =
      ∑ j, evalEval x y (Ψ j) • b j := by
    rw [Polynomial.evalEval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C, evalEval_mapBivariatePolynomial,
      Algebra.smul_def, mul_comm]
  rw [hsum]
  constructor
  · intro h
    exact Fintype.linearIndependent_iff.1 hb _ h
  · intro h
    simp [h]

theorem c3_of_dec (hJ : ZilberPinkModularCurves.J.J4b) (hD : CoefficientSpanDescent) (hC : ModularPolynomialDecomposition) : C3 := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := hJ N hN
  obtain ⟨q, b, Ψ, hb, hdec⟩ := hD Qb Φ
  exact ⟨q, Ψ, hC N hN Φ hΦ q b Ψ hb hdec⟩

theorem mem_algebraicClosure_of_modRel (h : ModularRelAlgebraic) (N : ℕ) (x y : ℂ) (hxy : ModRel N x y)
    (hx : x ∈ algebraicClosure ℚ ℂ) : y ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 (h N x y hxy (mem_algebraicClosure_iff.1 hx))

end

end ZilberPinkModularCurves.C
