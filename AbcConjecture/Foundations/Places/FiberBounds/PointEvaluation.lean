module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight
public import AbcConjecture.Foundations.Places.VolumeMonotonicity
import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation.Sum
import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation.Primes
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Degree
open Arith
variable {A : Arith} (d : Degree A) (C : ℝ)

def _root_.AbcFoundations.logPartOn (s : Finset Nat.Primes) (u : ℤ) : ℝ := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

def PointEvalLaw : Prop :=
  ∀ {k} (E : IntegerNodeData A k) (p : ℤ × ℤ) (ν : Twist A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.Off (qq p) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.degTw ν (E.Gam (2 * E.RR)) + ht p * (nrm (E.fib (qq p)) ^ 2 - E.RR ^ 2) +
        (E.RR + (E.fib (qq p)).mean) * ∑ v, (E.R v - (E.z v).mean) * logPartOn (𝔓 v) (E.u v p) -
        C * E.RR ^ 2 * Real.log (2 * E.RR) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.gainAt ℓ (E.u v p) (E.fib (qq p)) (E.z v) - d.Dnu ν (E.fib (qq p))) ∧
    ∀ v₀, E.gz v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.degTw ν (E.Gam (2 * E.RR)) + ht p * (nrm (E.fib (qq p)) ^ 2 - E.RR ^ 2) +
        (E.RR + (E.fib (qq p)).mean) * (∑ v, (E.R v - (E.z v).mean) * logPartOn (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).mean) * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.RR ^ 2 * Real.log (2 * E.RR) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.gainAt ℓ (E.u v p) (E.fib (qq p)) (E.z v) +
        d.bInf (E.fib (qq p)) (E.z v₀) E.RR (E.R v₀) (p.2 / p.1) - d.Dnu ν (E.fib (qq p))

end Degree
end AbcFoundations
