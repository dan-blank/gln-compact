import Functoriality.SmallRank.Assembly.GaloisComparison.Consistency
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FrobeniusReciprocity
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes

open scoped Matrix Topology

namespace GaloisComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData Module

theorem eps_cont (l : ℕ) [Fact l.Prime] : Continuous (AutomorphyLiftingStatement.eps l) := by
  have h := cyclotomicCharacter.continuous l ℚ CharactersWithLocalConditions.Qb
  have h2 := Units.continuous_val.comp h
  exact (continuous_algebraMap ℚ_[l] (AutomorphyLiftingStatement.Ql l)).comp (continuous_subtype_val.comp h2)

theorem eps_conj (l : ℕ) [Fact l.Prime] (g s : CharactersWithLocalConditions.G) : AutomorphyLiftingStatement.eps l (g⁻¹ * s * g) = AutomorphyLiftingStatement.eps l s := by
  rw [eps_mul, eps_mul, mul_right_comm, ← eps_mul, inv_mul_cancel, eps_one, one_mul]

end GaloisComparison
