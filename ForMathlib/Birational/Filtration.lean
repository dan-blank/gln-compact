import ForMathlib.CommutativeAlgebra.Generators
import ForMathlib.Valuation.Ball

open Filter Set

namespace Submodule

variable {F S : Type*} [CommRing F] [CommRing S] [Algebra F S]
  {Ψ : ℕ → Submodule F S} {U : Submodule F S} {a a' : S} {c c' : ℕ}

variable (Ψ) in
structure IsAlgebraFiltration : Prop where
  one_le (n) : 1 ≤ Ψ n
  mul_le (n n') : Ψ n * Ψ n' ≤ Ψ (n + n')

namespace IsAlgebraFiltration

variable (h : IsAlgebraFiltration Ψ)
include h

end Submodule.IsAlgebraFiltration
