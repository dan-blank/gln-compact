import Mathlib
import ZilberPink.ModularCurvesEffective.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective

open Metric Polynomial ZilberPinkModularCurves ZilberPinkModularCurves.H

noncomputable section

def Reg (G : ℂ[X][X]) (S : Finset ℂ) : Prop :=
  ∀ t, t ∉ S → (∀ l, G.coeff l ≠ 0 → (G.coeff l).eval t ≠ 0) ∧ evalEval t 0 G ≠ 0 ∧
    evalEval t 1728 G ≠ 0 ∧ ∀ y, evalEval t y G = 0 → evalEval t y (derivative G) ≠ 0
structure Model (M : ℕ) {n : ℕ} (C : Curve n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) :
    Prop where
  mem : i ∈ C.S
  GApplyEq : G i = X - Polynomial.C X
  bideg : ∀ k ∈ C.S, BiDeg M (G k)
  reg : ∀ k ∈ C.S, Reg (G k) S
  zero : ∀ k ∈ C.S, ∀ x ∈ C.V, evalEval (x i) (x k) (G k) = 0
  fib : ∀ k ∈ C.S, ∀ t : ℂ, (G k).map (evalRingHom t) ≠ 0
  ne : S.Nonempty
  card : S.card ≤ M ^ 4
  onv : ∀ (Ω : Set ℂ) (x : ℂ → Fin n → ℂ) (u₀ : ℂ), IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k ∈ C.S, ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ∉ C.S → ∀ u ∈ Ω, x u k = C.c k) → x u₀ i ∉ S → x u₀ ∈ C.V → ∀ u ∈ Ω, x u ∈ C.V
def MatrixEntryBound : Prop :=
  ∀ (B X : ℝ) (z w : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), 1 ≤ B → 1 ≤ X → 1 / 2 ≤ z.im → |z.re| ≤ B →
    1 / 2 ≤ w.im → |w.re| ≤ B → MobiusRel g z w → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ 100 * B ^ 2 * X ^ 2
def LargeGaloisOrbitBound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (ZilberPinkModularCurves.C.RationalAdjoinTuple t) x → IsAlgebraic (ZilberPinkModularCurves.C.RationalAdjoinTuple t) y →
          (minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) x).natDegree ≤ m → (minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) y).natDegree ≤ m →
            ¬ IsCMValue x → ModRel N x y → (N : ℝ) ≤ (2 * A * m) ^ kap B) ∧
        ∀ x : ℂ, IsAlgebraic (ZilberPinkModularCurves.C.RationalAdjoinTuple t) x → (minpoly (ZilberPinkModularCurves.C.RationalAdjoinTuple t) x).natDegree ≤ m → IsCMValue x →
          IsCMValueDiscriminantLe ((2 * A * m) ^ kap B) x ∧
            ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ kap B ∧ ModRel N x x
end

end ModularCurvesEffective
