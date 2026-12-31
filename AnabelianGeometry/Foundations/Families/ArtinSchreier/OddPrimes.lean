import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open Matrix

def IsTraceAddChar {F : Type} [Field F] (p : ℕ) (ψ : F → AlgebraicClosure ℚ) : Prop :=
  ψ 0 = 1 ∧ (∀ a b, ψ (a + b) = ψ a * ψ b) ∧ (∃ a, ψ a ≠ 1) ∧ ∀ a, ψ (a ^ p) = ψ a

def IsFaithfulMulChar {F : Type} [Field F] (χ : F → AlgebraicClosure ℚ) : Prop :=
  χ 0 = 0 ∧ χ 1 = 1 ∧ (∀ a b, χ (a * b) = χ a * χ b) ∧ ∀ a, a ≠ 0 → χ a = 1 → a = 1

def TwistedQuadraticSum {F : Type} [Field F] [Fintype F] (ψ χ : F → AlgebraicClosure ℚ) (t : F) :
    AlgebraicClosure ℚ :=
  ∑ x : F, ψ (x ^ 2 + t * x) * χ x

def QuadraticGaussSumProduct {F : Type} [Field F] [Fintype F] (ψ χ : F → AlgebraicClosure ℚ) (t : F) :
    AlgebraicClosure ℚ :=
  (∑ s : F, ψ (s ^ 2 + t * s)) * ∑ n : F, ψ (-2 * n) * χ n

end G
end PadicSections
