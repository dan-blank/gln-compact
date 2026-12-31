import ForMathlib.Growth.Scale
import ForMathlib.LinearAlgebra.Determinant.Cramer
import ForMathlib.LinearAlgebra.SmallEntries.EntryBound
import ForMathlib.LinearAlgebra.Determinant.Pivoting
import ForMathlib.Analysis.SumBounds
import ForMathlib.LinearAlgebra.PositiveForm.Basic

open Matrix

namespace Matrix

variable {m n R S : Type*} [Fintype m] [DecidableEq m] [CommRing R] [CommRing S]

end Matrix

variable {σ n R S : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] [CommRing S]

def Matrix.wedge (y : n → R) : (n → R) →ₗ[R] n × n → R :=
  .pi fun p ↦ y p.1 • .proj p.2 - y p.2 • .proj p.1
