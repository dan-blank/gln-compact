import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernel

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.K
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {D : CurveWithCusps X} {H : Subgroup X.Au} {V : X.ValuationRings}
theorem Kp_le_J_implicit : ProPQuotientKernel₂ D ≤ D.J := sInf_le ⟨(curveWithCusps_le_self D).1, by rw [Subgroup.subgroupOf_self]; infer_instance, 0, by simp⟩
end ProPGrothendieck.CurvesOverTowers.K
