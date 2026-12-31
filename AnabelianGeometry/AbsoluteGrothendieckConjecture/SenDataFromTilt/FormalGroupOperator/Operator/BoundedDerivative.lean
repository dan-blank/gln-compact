import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.Linearity

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem sharpRadiusElement_norm_pos_and_lt_one {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (vb : Cb) (n : ℕ) (h0 : 0 < ‖vb‖) (h1 : ‖vb‖ < 1) :
    0 < ‖sharpRadiusElement p TD vb n‖ ∧ ‖sharpRadiusElement p TD vb n‖ < 1 := by
  unfold sharpRadiusElement
  rw [TD.sharp_norm]
  set y := (iterateFrobeniusEquiv Cb p (n + 2)).symm vb with hy
  have hyp : y ^ (p ^ (n + 2)) = vb := by
    have := (iterateFrobeniusEquiv Cb p (n + 2)).apply_symm_apply vb
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
    exact this
  have hN : p ^ (n + 2) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hn : ‖y‖ ^ (p ^ (n + 2)) = ‖vb‖ := by rw [← norm_pow, hyp]
  constructor
  · rcases (norm_nonneg y).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow hN] at hn; linarith
  · by_contra hc
    push Not at hc
    have := one_le_pow₀ (n := p ^ (n + 2)) hc
    linarith

variable {R : ℕ}

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
