import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.RankinSelbergPoles
import GaussianModel.MaassForms.Automorphic.LSeries.PrimeSums
import GaussianModel.Foundations.Integers.PrimeIntervals

noncomputable section

namespace SteinbergRankThree.Full.Cases

open Real (log norm_of_nonneg rpow_le_one_of_one_le_of_nonpos abs_rpow_of_nonneg one_le_rpow rpow_neg rpow_add rpow_le_rpow_of_exponent_le rpow_mul_natCast)
open Filter Topology ComplexConjugate AutomorphicGLn.Statement AutomorphicGLn.Converse.Rational

def large : Filter ℕ := map (α := Nat.Primes) (fun p => p.1) cofinite

instance : large.NeBot := (@cofinite_neBot _ Nat.infinite_setOfPred_prime.to_subtype).map _

variable {t u w : ℝ → Nat.Primes → ℝ} {m n : ℝ} {f g e : ℕ → ℝ}

end SteinbergRankThree.Full.Cases
