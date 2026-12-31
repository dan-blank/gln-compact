import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BoundFromCoordinates
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultivariableSenOperator.Leaf
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem base_lin_nsmul (S : W4Base p Cp G) (m : ℕ) (a : padicRationalSpace p S.h) :
    S.lin (m • a) = m • S.lin a := by
  induction m with
  | zero => rw [zero_smul, zero_smul, aedeca_lin_zero]
  | succ m ih => rw [succ_nsmul, succ_nsmul, aedeca_lin_add, ih]

theorem rho_mem_admissibleNormRadii (hp3 : 3 ≤ p) (m : ℕ) : torsionPointRadius p m ∈ admissibleNormRadii ℂ_[p] p :=
  (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tiltRadiiCofinal_holds p hp3 _ (AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p (by omega))).2.2.2.2.1 m

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
