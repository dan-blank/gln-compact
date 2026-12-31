import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.BoundedDerivative
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem norm_padicIntReduction_le_one (Cb : Type) [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CharP Cb p] (x : ℤ_[p]) : ‖padicIntReduction p Cb x‖ ≤ 1 := by
  unfold padicIntReduction
  rw [RingHom.comp_apply]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (PadicInt.toZMod x : ZMod p) = (n : ZMod p) :=
    ⟨(PadicInt.toZMod x).val, (ZMod.natCast_zmod_val _).symm⟩
  rw [hn, map_natCast]
  exact IsUltrametricDist.norm_natCast_le_one Cb n

theorem smul_sharpRadiusElement {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (vb : Cb) (n : ℕ) (σ : baseGaloisGroup p) :
    σ • sharpRadiusElement p TD vb n = TD.sharp (σ • (iterateFrobeniusEquiv Cb p (n + 2)).symm vb) := by
  unfold sharpRadiusElement
  rw [TD.sharp_equiv]

theorem norm_smul_sharpRadiusElement {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (vb : Cb) (n : ℕ) (σ : baseGaloisGroup p) :
    ‖σ • sharpRadiusElement p TD vb n‖ = ‖sharpRadiusElement p TD vb n‖ := by
  rw [smul_sharpRadiusElement, TD.sharp_norm, TD.isom]
  unfold sharpRadiusElement
  rw [TD.sharp_norm]

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
