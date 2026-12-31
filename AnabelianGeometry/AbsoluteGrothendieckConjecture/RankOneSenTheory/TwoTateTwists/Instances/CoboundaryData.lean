import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SubstitutionNearIdentity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmMatrix
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.ChainRule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.ActionCommutes
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Properties

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem X_mem_padicMaximalIdeal {h : ℕ} (i : Fin h) : (X i : padicIntMvPowerSeries p h) ∈ padicSeriesMaximalIdeal p h :=
  Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem C_prime_mem_padicMaximalIdeal {h : ℕ} : (C (p : ℤ_[p]) : padicIntMvPowerSeries p h) ∈ padicSeriesMaximalIdeal p h :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem one_add_X_pow_sub_one_mem_pow_succ {h : ℕ} (i : Fin h) (K : ℕ) : ((1 + X i) ^ (p ^ K) - 1 : padicIntMvPowerSeries p h) ∈ padicSeriesMaximalIdeal p h ^ (K + 1) := by
  induction K with
  | zero => simpa using X_mem_padicMaximalIdeal (p := p) i
  | succ K ih =>
    set Q : padicIntMvPowerSeries p h := (1 + X i) ^ (p ^ K) - 1 with hQ
    have e : ((1 + X i) ^ (p ^ (K + 1)) - 1 : padicIntMvPowerSeries p h) = (1 + Q) ^ p - 1 := by
      rw [hQ, pow_succ, pow_mul]; ring
    have e2 : (1 + Q) ^ p - 1 =
        ∑ m ∈ Finset.range p, Q ^ (m + 1) * ((p.choose (m + 1) : ℕ) : padicIntMvPowerSeries p h) := by
      rw [add_comm, add_pow, Finset.sum_range_succ']
      simp
    rw [e, e2]
    refine Ideal.sum_mem _ fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hQm : Q ^ (m + 1) ∈ padicSeriesMaximalIdeal p h ^ (K + 1) := by
      rw [pow_succ]; exact Ideal.mul_mem_left _ _ ih
    rcases lt_or_ge (m + 1) p with hlt | hge
    · obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_self (by omega) hlt
      rw [hc, Nat.cast_mul, show ((p : ℕ) : padicIntMvPowerSeries p h) = C (p : ℤ_[p]) by simp, ← mul_assoc]
      refine Ideal.mul_mem_right _ _ ?_
      have := Ideal.mul_mem_mul hQm (C_prime_mem_padicMaximalIdeal (p := p))
      rwa [← pow_succ] at this
    · have hmp : m + 1 = p := by omega
      rw [hmp, Nat.choose_self, Nat.cast_one, mul_one]
      have := Ideal.pow_mem_pow ih p
      rw [← pow_mul] at this
      exact Ideal.pow_le_pow_right (by nlinarith) this

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
