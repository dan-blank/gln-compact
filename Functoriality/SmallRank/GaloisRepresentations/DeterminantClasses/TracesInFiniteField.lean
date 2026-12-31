import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CurveStepStatement
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.ImageOfTwist
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Functoriality.SmallRank.Assembly.GaloisComparison.CentreMap
import Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
namespace ResidualTraceField
open PolarisedDeformation DworkFamily DworkFamily.F

lemma pow_unit {p : ℕ} [Fact p.Prime] (t : kl p) : ∃ k : ℕ, 0 < k ∧ t ^ (p ^ k) = t := by
  have pp : p.Prime := Fact.out
  by_cases h : t = 0
  · exact ⟨1, one_pos, by simp [h, pp.pos.ne']⟩
  obtain ⟨m, cop, hm⟩ := GaloisComparison.fin_order_kl (Units.mk0 t h)
  have m0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exact absurd (by simpa using cop) pp.ne_one
    · exact h0
  have hm' : t ^ m = 1 := by simpa using congrArg Units.val hm
  refine ⟨m.totient, Nat.totient_pos.2 m0, ?_⟩
  have e : p ^ m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient cop.symm
  have : t ^ (p ^ m.totient) = t ^ 1 := by
    rw [← Nat.div_add_mod (p ^ m.totient) m, pow_add, pow_mul, hm', one_pow, one_mul]
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · have : p ^ m.totient % m = 1 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt h1] using e
      rw [this]
    · have : m = 1 := by omega
      subst this
      have t1 : t = 1 := by simpa using hm'
      simp [t1]
  simpa using this

end ResidualTraceField

end DworkFamily.Q
