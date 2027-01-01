import GaussianModel.SteinbergRankThree.ArithmeticGroup.SimpleAlgebra
import Mathlib.Tactic

namespace SteinbergRankThree.Hasse
open Module Matrix

variable [Datum] {F K : Type} [Field F] [Algebra E F] [Field K] [Algebra E K] {ζ : K} {c j : Alg K}

variable (K) in
def Isotropic : Prop := ∃ x : Alg K, x ≠ 0 ∧ reducedNorm₂ x = 0

end SteinbergRankThree.Hasse
