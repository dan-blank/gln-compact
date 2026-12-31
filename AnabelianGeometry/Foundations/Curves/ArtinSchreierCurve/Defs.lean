import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def artinSchreierRatFuncPoly (K : Type) [Field K] (p : ℕ) (f : K[X]) : (RatFunc K)[X] :=
  X ^ p - X - C (algebraMap K[X] (RatFunc K) f)

variable {K : Type} [Field K] {p : ℕ} {f : K[X]}

example : Algebra K (AdjoinRoot (artinSchreierRatFuncPoly K p f)) := inferInstance
example : IsScalarTower K (RatFunc K) (AdjoinRoot (artinSchreierRatFuncPoly K p f)) := inferInstance
example : IsScalarTower K K[X] (AdjoinRoot (artinSchreierRatFuncPoly K p f)) := inferInstance

end G
end PadicSections
