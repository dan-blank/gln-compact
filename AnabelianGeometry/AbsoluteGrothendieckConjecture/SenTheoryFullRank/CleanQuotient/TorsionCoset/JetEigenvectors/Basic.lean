import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.LeafAssembly
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogBoundedDerivation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmAction

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def taylorJetComp {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) {h : ℕ}
    (P : padicComplexPowerSeries p h → S.PS) (χ : AddChar (padicRationalSpace p S.h) Cp) (n : ℕ) (f : padicComplexPowerSeries p h) : S.PS :=
  leafTaylorMap Y χ n (P f)

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.J
