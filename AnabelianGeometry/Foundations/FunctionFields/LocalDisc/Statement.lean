import Mathlib

namespace PadicSections
namespace H

def ArtinSchreierRingIsDomain : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [CharP k q], q ≠ 2 →
    IsDomain (AdjoinRoot (Polynomial.X ^ q - Polynomial.X - Polynomial.C (Polynomial.X ^ 2) :
      Polynomial (Polynomial k)))

end H
end PadicSections
