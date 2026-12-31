import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def fourierInversionCoeffBound : Prop :=
  ∀ (d n : ℕ) (f : MvPowerSeries (Fin d) ℂ_[p]) (P : ℝ),
    f ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) → polyradiusGaussNorm (fun _ => torsionPointRadius p n) f ≤ P →
    ∀ a : Fin d → ℕ,
      ‖((p : ℂ_[p]) ^ (n * d))⁻¹ *
          ∑ ζ ∈ Fintype.piFinset (fun _ : Fin d => Polynomial.nthRootsFinset (p ^ n) (1 : ℂ_[p])),
            evalCpPowerSeries p (fun k => ζ k - 1) f * ∏ k, (ζ k ^ a k)⁻¹‖ ≤ (p : ℝ) ^ d * P

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
