import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.Basic
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.PadicCompletion
import GaussianModel.SteinbergRankThree.ArithmeticGroup.SimpleAlgebra

noncomputable section

namespace SteinbergRankThree.Places

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology Matrix Function

variable {K : Type} [NontriviallyNormedField K]

variable [Datum]

section
variable [Algebra E K]

private theorem reducedNorm_eq_algebraMap_mul (x : Alg K) : reducedNorm₂ x = algebraMap E K 6⁻¹ * (trd x ^ 3 - 3 * trd x * trd (x ^ 2) + 2 * trd (x ^ 3)) := rfl

theorem reducedNorm_algebraMap_add (t : K) (x : Alg K) : reducedNorm₂ (algebraMap K _ t + x) = t ^ 3 + trd x * t ^ 2 + reducedMiddleCoeff x * t + reducedNorm₂ x := by
  have := charZero_of_injective_algebraMap (algebraMap E K).injective
  simp [reducedNorm_eq_algebraMap_mul, reducedMiddleCoeff, Algebra.algebraMap_eq_smul_one t, pow_succ, mul_add, add_mul, map_ofNat]; ring

end

end SteinbergRankThree.Places
