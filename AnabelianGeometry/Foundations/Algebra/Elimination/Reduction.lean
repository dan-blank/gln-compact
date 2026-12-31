import Mathlib

namespace PadicSections
namespace G

open MvPolynomial

def E1Trdeg : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Algebra.trdeg k K = 1 →
    ∀ (r : ℕ) (Q : Ideal (MvPolynomial (Fin r) K)), Q.IsPrime →
      (∀ q : MvPolynomial (Fin r) k, q ≠ 0 → MvPolynomial.map (algebraMap k K) q ∉ Q) →
      Q = ⊥ ∨ ∃ j : Fin r, ∀ q ∈ Q, j ∉ q.vars → q = 0

end G
end PadicSections
