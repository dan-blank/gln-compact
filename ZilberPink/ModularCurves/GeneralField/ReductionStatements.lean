import Mathlib
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.LocalBranches.Statements
import ZilberPink.ModularCurves.JInvariant.Statements
import ZilberPink.ModularCurves.GeneralField.Statements
import ZilberPink.ModularCurves.GaloisOrbits.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C

noncomputable section

def IsNormalisedSpecialPair {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then IsCMValue (x i) else ¬ IsCMValue (x i) ∧ ∃ N : ℕ, ModRel N (x i) (x k)

def ModularRelSelfFinite : Prop := ∀ N : ℕ, 2 ≤ N → {x : ℂ | ModRel N x x}.Finite

def C2stab : Prop :=
  ∀ (N : ℕ) (σ : ℂ →+* ℂ) (x : ℂ), ModRel N x x → ModRel N (σ x) (σ x)

def ModularRelSelfAlgebraic : Prop := ∀ N : ℕ, 2 ≤ N → ∀ x : ℂ, ModRel N x x → x ∈ algebraicClosure ℚ ℂ

def LargeOrbitOverField : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → IsogenyEstimate.AbcPoly A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (RationalAdjoinTuple t) x → IsAlgebraic (RationalAdjoinTuple t) y →
          (minpoly (RationalAdjoinTuple t) x).natDegree ≤ m → (minpoly (RationalAdjoinTuple t) y).natDegree ≤ m →
            ¬ IsCMValue x → ModRel N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
        ∀ x : ℂ, IsAlgebraic (RationalAdjoinTuple t) x → (minpoly (RationalAdjoinTuple t) x).natDegree ≤ m → IsCMValue x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ ModRel N x x

def CTower : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
      ∃ K0 : IntermediateField (RationalAdjoinTuple t) ℂ, FiniteDimensional (RationalAdjoinTuple t) K0 ∧
        ∀ σ : ℂ →ₐ[K0] ℂ, ∀ x ∈ ComplexZeroSet p, (fun a => σ (x a)) ∈ ComplexZeroSet p

def CurveCoreBoundOfAbc : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → NotSpecialOn {i, k, i', k'} p →
          {x | x ∈ ComplexZeroSet p ∧ IsNormalisedSpecialPair x i k ∧ IsNormalisedSpecialPair x i' k'}.Finite

def CoreImplication : Prop :=
  C1 → G0 → ZilberPinkModularCurves.G.G1b → ZilberPinkModularCurves.J.IsCMIffModularRelSelf → CurvePointCount → LargeOrbitOverField → CTower → CurveCoreBoundOfAbc

theorem modularRelSelfStable_of_transport (h : ZilberPinkModularCurves.G.G1b) : C2stab := fun N σ x hx => h σ N x x hx

end

end ZilberPinkModularCurves.C
