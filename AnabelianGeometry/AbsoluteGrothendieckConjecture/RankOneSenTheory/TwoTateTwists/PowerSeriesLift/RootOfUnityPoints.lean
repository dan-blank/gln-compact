import AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.Representation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.GaloisActionTorsionPoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Eigenvectors

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  Polynomial

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem root_pow_sub {K : Type} [NormedField K] [IsUltrametricDist K] {ζ : K} (hζ : ‖ζ‖ = 1)
    (i : ℕ) : ‖ζ ^ i - 1‖ ≤ ‖ζ - 1‖ := by
  have e := (Commute.all ζ 1).geom_sum₂_mul i
  simp only [one_pow, mul_one] at e
  rw [← e, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_pow, hζ, one_pow]

theorem norm_primitiveRoot_sub_one_pow_eq_inv {k : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    ‖ζ - 1‖ ^ (p ^ k * (p - 1)) = (p : ℝ)⁻¹ := by
  have hn : 0 < p ^ (k + 1) := pow_pos hp.out.pos _
  have hζ1 : ‖ζ‖ = 1 := AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful.normedField_norm_eq_one_of_pow_eq_one hn hζ.pow_eq_one
  have hall : ∀ μ ∈ primitiveRoots (p ^ (k + 1)) ℂ_[p], ‖1 - μ‖ = ‖ζ - 1‖ := by
    intro μ hμ
    rw [mem_primitiveRoots hn] at hμ
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
    obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
    have hμ1 : ‖μ‖ = 1 := AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful.normedField_norm_eq_one_of_pow_eq_one hn hμ.pow_eq_one
    rw [norm_sub_rev]
    refine le_antisymm ?_ ?_
    · rw [← hi]; exact root_pow_sub hζ1 i
    · rw [← hj]; exact root_pow_sub hμ1 j
  have h1 : ((p : ℕ) : ℂ_[p]) = ∏ μ ∈ primitiveRoots (p ^ (k + 1)) ℂ_[p], (1 - μ) := by
    have := congrArg (Polynomial.eval (1 : ℂ_[p])) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    rw [eval_one_cyclotomic_prime_pow, eval_prod] at this
    simpa using this
  have h2 := congrArg norm h1
  rw [norm_prod, Finset.prod_congr rfl hall, Finset.prod_const, hζ.card_primitiveRoots,
    Nat.totient_prime_pow_succ hp.out, (rankOneBaseCp p).norm_p] at h2
  exact h2.symm

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
