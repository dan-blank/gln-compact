import Functoriality.SmallRank.Statements.SymmetricPowerDeduction.GaloisHypotheses
import Functoriality.SmallRank.Statements.AutomorphyLifting.GlobalHypotheses
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra

namespace GaloisComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData

theorem eps_mul (l : ℕ) [Fact l.Prime] (g h : CharactersWithLocalConditions.G) :
    AutomorphyLiftingStatement.eps l (g * h) = AutomorphyLiftingStatement.eps l g * AutomorphyLiftingStatement.eps l h := by
  have : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  simp only [AutomorphyLiftingStatement.eps, this, map_mul, Units.val_mul, PadicInt.coe_mul]

theorem eps_one (l : ℕ) [Fact l.Prime] : AutomorphyLiftingStatement.eps l 1 = 1 := by
  have := eps_mul l 1 1
  rw [mul_one] at this
  exact (mul_eq_left₀ (AutomorphyLiftingStatement.eps_ne _)).1 this.symm

end GaloisComparison
