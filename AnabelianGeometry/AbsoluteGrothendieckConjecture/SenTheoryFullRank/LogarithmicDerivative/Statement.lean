import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section

def approxLogDerivEigenvalue : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
    ∀ (M n : ℕ), L.n0 + M ≤ n → ∀ Q1 ∈ S.A n ⊤, ∀ Q2 ∈ S.A n ⊤, Q1 ≠ 0 → Q2 ≠ 0 →
    ∀ (y : Cp) (ε : ℝ),
      S.snorm (Y.dA n Q1 * Q2 - Q1 * Y.dA n Q2 - S.mono 0 (MvPowerSeries.C y) * (Q1 * Q2)) ≤
        ε * (S.snorm Q1 * S.snorm Q2) →
      ∃ b ∈ S.lat 0, ‖y - S.be b‖ ≤ max (C0 * ((p : ℝ) ^ M)⁻¹) ((p : ℝ) ^ (S.h * M) * ε)

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative
